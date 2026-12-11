# 结构刚度计算器：形式化证明 + 稀疏装配核

不同供应商的桁架单元拼成一张全局刚度表。本仓库交付三部分：

1. **`lean/`** — Lean 4 形式化：单元局部自由度编号、有理数矩阵、局部→全局有向映射，
   以及两条已证明的定理（反向编号不变性、分区合并 ≡ 密集规范）。
2. **`kernel/`** — 可运行的稀疏装配核（C11，单文件，零依赖）。
3. **`bench/`** — 120 万两节点单元基准：装配 + 一次探测乘法。

## 目录

```
lean/Stiffness/
  Core.lean       有限和 sumTo / sumList、Laws 代数法则类、求和引理
  Assembly.lean   Elem（局部编号 n、矩阵 K、有向映射 g）、稀疏条目、密集规范、
                  sparse_eq_dense、dense_partition（任意分区合并）
  Reversal.lean   Elem.reverse、bf_reverse（反向编号双线性型不变）
  Bilinear.lean   sparseBF_eq_dense_form（纤维分解）、sparseBF_eq_denseBF
  Rat.lean        Laws Rat 实例（Lean 4.24 核心库 Init.Data.Rat）
  Checks.lean     native_decide 自检：重复自由度、空分区、系数抵消归零
kernel/stiff.c    稀疏装配核（CSR、两遍计数 + 散布、精确零剔除、版本化表库）
bench/            确定性单元生成器 + 基准脚本
tests/            端到端版本语义 CLI 测试
```

## Lean 定理 ↔ 需求对照

| 需求 | 定理（文件） |
|---|---|
| 局部自由度编号 / 有理数矩阵 / 有向映射 | `Elem α`：`n : Nat`、`K : Nat → Nat → α`、`g : Nat → Nat`（Assembly.lean）；`Laws Rat` 实例（Rat.lean） |
| 单元反向编号并搬移系数后全局双线性型不变 | `Elem.bf_reverse`（Reversal.lean）；整表版本 `bf_reverse_all`、`sparseBF_reverse_all` |
| 任意分区合并的稀疏条目 ≡ 密集规范 | `sparse_eq_dense`（装配值逐点相等）、`dense_partition`（`sumList (parts.map (dense · u v)) = dense parts.flatten u v`，空分区贡献 0）、`sparseBF_eq_denseBF`（Bilinear.lean，含索引重叠求和） |
| 抵消归零 | `sparseBF_keepIf`：删去零系数条目不改变双线性形式；Checks.lean 中 `3/2` 与 `-3/2` 恰好抵消的 `native_decide` 实例 |
| 自检：重复自由度 / 无单元分区 / 系数抵消 | Checks.lean（`native_decide`）+ `stiff selftest`（C 侧镜像） |

所有定理对任意满足 `Laws`（加法交换幺半群 + 零吸收乘法 + 右分配律）的系数类型证明，
实例化到 `Rat`。构建：

```sh
cd lean && lake build          # toolchain: leanprover/lean4:v4.24.0
```

（本容器无系统 C 编译器时用 `LEAN_CC=/tmp/zigcc.sh lake build`，
`zig cc` 来自 pip 包 `ziglang`；`native_decide`/`#eval` 需要它。）

## 装配核

```sh
cd kernel && cc -O2 -std=c11 -o stiff stiff.c     # 或 make

./stiff bench   <elements.txt> [parts]   # 装配 + 探测 SpMV，打印计时/峰值内存
./stiff publish <dbdir> <elements.txt>   # 校验 → 构建 → 原子切版
./stiff probe   <dbdir>                  # 经 current 符号链接读当前版，一次 SpMV
./stiff selftest                         # 11 项自检
```

### 单元文件格式

```
TRUSS1 <num_nodes>
E <a> <b> <k>          # k 为十进制或 p/q 有理数；局部矩阵 [[k,-k],[-k,k]]，g=[a,b]
...
END <num_E_lines> <fnv1a64_hex>   # 防截断尾记录：E 行数 + 全部 E 行字节的 FNV-1a
```

### 版本语义

- 表库存放 `table.vN.bin`，`current` 符号链接指向当前版；切换用 `rename` 原子完成。
- **上传中断**（文件被截断：缺失/残缺的 END 尾记录、校验和不符）→ 退出码 3，
  打印 `upload incomplete: … — keeping previous version`，`current` 不动，查询仍指向上一版。
- **单元指向不存在的节点** → 退出码 2，打印
  `<文件>:<行> (byte <偏移>): element references node <id>, but only <n> nodes declared — refusing to switch version`，
  拒绝切版。
- 语法错误 → 退出码 4；I/O 错误 → 退出码 1。任何校验失败都不会触碰 `current`。

### 自检覆盖（`stiff selftest`，全部 PASS）

重复自由度求和、空分区合并、系数恰好抵消（条目剔除 + 探测为零）、
反向编号不变性、正常发布、坏节点引用拒绝、上传中断拒绝、
中断后查询仍在上一版、空单元列表发布、发布后版本号递增。

## 基准

```sh
./bench/run_bench.sh     # 生成 120 万元件（确定性 xorshift64*），跑基准并校验限值
```

实测（2 vCPU 容器，最终验证轮；多次运行在 0.3–0.7 s 间波动）：

| 指标 | 实测 | 限值 |
|---|---|---|
| 单元数 | 1 200 000（700 000 节点，nnz = 2 905 821） | — |
| 解析 | 0.463 s | — |
| 装配 | 0.139 s | — |
| 探测 SpMV | 0.012 s | — |
| **总时间** | **0.614 s** | ≤ 60 s |
| **峰值内存** | **126 MiB** | ≤ 768 MiB |

分区正确性：同一元件文件按 8 分区分别装配再合并，nnz 与校验和和整体装配完全一致。

## 测试

```sh
./kernel/stiff selftest        # 内核自检（11 项）
./tests/test_versions.sh       # 端到端版本语义（21 项：三种截断点、篡改、坏节点、切版）
./bench/run_bench.sh           # 基准 + 限值校验
cd lean && lake build          # 全部定理 + native_decide 自检
```
