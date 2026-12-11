/-
  Stiffness.Assembly — elements, sparse entry lists, the dense
  specification, and the two main equivalence theorems:

  * `sparse_eq_dense` — the assembled sparse table agrees with the dense
    specification entry by entry; overlapping indices are summed.
  * `dense_partition` — merging partial assemblies over *any* partition
    of the element list (including empty partitions) yields the dense
    specification.
-/
import Stiffness.Core

namespace Stiffness

/-- One finite element from a vendor: `n` local degrees of freedom
    (numbered `0 … n-1`), a rational local stiffness matrix `K`, and the
    directed local→global dof map `g`.  `K` and `g` are only meaningful
    on indices `< n`. -/
structure Elem (α : Type u) where
  n : Nat
  K : Nat → Nat → α
  g : Nat → Nat

section

variable {α : Type u} [Add α] [Mul α] [Zero α] [Laws α]

/-- The sparse triples one element contributes: for every local dof pair
    `(i, j)` the coefficient `K i j` lands at global position `(g i, g j)`. -/
def Elem.entries (e : Elem α) : List (Nat × Nat × α) :=
  (listOfTo e.n fun i => listOfTo e.n fun j => (e.g i, e.g j, e.K i j)).flatten

/-- Dense specification of one element's global `(u, v)` entry: the sum of
    all local coefficients whose mapped position equals `(u, v)`. -/
def Elem.contrib (e : Elem α) (u v : Nat) : α :=
  sumTo e.n fun i => sumTo e.n fun j =>
    if e.g i = u ∧ e.g j = v then e.K i j else 0

/-- Coefficient of a sparse triple when it sits at `(u, v)`, else zero. -/
def sel (t : Nat × Nat × α) (u v : Nat) : α :=
  if t.1 = u ∧ t.2.1 = v then t.2.2 else 0

/-- Assembled value at `(u, v)` of a sparse entry list: entries with
    overlapping indices are summed. -/
def asmVal (L : List (Nat × Nat × α)) (u v : Nat) : α :=
  sumList (L.map fun t => sel t u v)

/-- The sparse entry list of a whole model: every element scatters its
    local matrix into global coordinates. -/
def sparse : List (Elem α) → List (Nat × Nat × α)
  | [] => []
  | e :: es => e.entries ++ sparse es

/-- Dense specification of the global stiffness table. -/
def dense (es : List (Elem α)) (u v : Nat) : α :=
  sumList (es.map fun e => e.contrib u v)

theorem asmVal_append (L₁ L₂ : List (Nat × Nat × α)) (u v : Nat) :
    asmVal (L₁ ++ L₂) u v = asmVal L₁ u v + asmVal L₂ u v := by
  simp [asmVal, List.map_append, sumList_append]

/-- Per element, the assembled sparse value equals the dense contribution:
    this is where overlapping local indices get summed. -/
theorem asmVal_entries (e : Elem α) (u v : Nat) :
    asmVal e.entries u v = e.contrib u v := by
  unfold Elem.entries Elem.contrib asmVal
  rw [sumList_map_flatten_listOfTo]
  apply sumTo_congr; intro i _
  rw [sumList_map_listOfTo]
  apply sumTo_congr; intro j _
  rfl

/-- **Sparse ≡ dense**: the assembled sparse table agrees with the dense
    specification at every global position. -/
theorem sparse_eq_dense (es : List (Elem α)) (u v : Nat) :
    asmVal (sparse es) u v = dense es u v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [sparse, dense, asmVal_append, asmVal_entries, ih, sumList_cons,
          List.map_cons]

theorem dense_append (es₁ es₂ : List (Elem α)) (u v : Nat) :
    dense (es₁ ++ es₂) u v = dense es₁ u v + dense es₂ u v := by
  simp [dense, List.map_append, sumList_append]

theorem dense_nil (u v : Nat) : dense ([] : List (Elem α)) u v = 0 := rfl

/-- **Partition merge**: assembling each part of an arbitrary partition of
    the element list and adding the partial tables yields the dense
    specification.  Empty parts contribute `0`. -/
theorem dense_partition (ps : List (List (Elem α))) (u v : Nat) :
    sumList (ps.map fun p => dense p u v) = dense ps.flatten u v := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.flatten, dense_append, ih, sumList_cons,
                          List.map_cons]

theorem dense_partition_of (ps : List (List (Elem α))) {es : List (Elem α)}
    (h : ps.flatten = es) (u v : Nat) :
    sumList (ps.map fun p => dense p u v) = dense es u v := by
  rw [dense_partition, h]

theorem sparse_append (es₁ es₂ : List (Elem α)) :
    sparse (es₁ ++ es₂) = sparse es₁ ++ sparse es₂ := by
  induction es₁ with
  | nil => rfl
  | cons e es ih => simp [sparse, ih, List.append_assoc]

theorem sparse_flatten (ps : List (List (Elem α))) :
    sparse ps.flatten = (ps.map sparse).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.flatten, sparse_append, ih]

/-- The global bilinear form of a sparse entry list with global vectors
    `x`, `y`: `Σ (u,v,w) ∈ L, w · x u · y v`. -/
def sparseBF (L : List (Nat × Nat × α)) (x y : Nat → α) : α :=
  sumList (L.map fun t => t.2.2 * x t.1 * y t.2.1)

theorem sparseBF_append (L₁ L₂ : List (Nat × Nat × α)) (x y : Nat → α) :
    sparseBF (L₁ ++ L₂) x y = sparseBF L₁ x y + sparseBF L₂ x y := by
  simp [sparseBF, List.map_append, sumList_append]

/-- **Cancellation to zero**: dropping entries whose coefficient is zero
    does not change the bilinear form. -/
theorem sparseBF_keepIf {p : (Nat × Nat × α) → Bool} {L : List (Nat × Nat × α)}
    (x y : Nat → α) (h : ∀ t ∈ L, p t = false → t.2.2 = 0) :
    sparseBF (keepIf p L) x y = sparseBF L x y := by
  apply sumList_map_keepIf
  intro t ht hp
  rw [h t ht hp, Laws.zero_mul, Laws.zero_mul]

/-- The global bilinear form contributed by one element:
    `Σᵢ Σⱼ K i j · x (g i) · y (g j)`. -/
def Elem.bf (e : Elem α) (x y : Nat → α) : α :=
  sumTo e.n fun i => sumTo e.n fun j => e.K i j * x (e.g i) * y (e.g j)

theorem sparseBF_entries (e : Elem α) (x y : Nat → α) :
    sparseBF e.entries x y = e.bf x y := by
  unfold Elem.entries Elem.bf sparseBF
  rw [sumList_map_flatten_listOfTo]
  apply sumTo_congr; intro i _
  rw [sumList_map_listOfTo]

/-- The bilinear form of the sparse entry list is the sum of the
    per-element bilinear forms. -/
theorem sparseBF_sparse (es : List (Elem α)) (x y : Nat → α) :
    sparseBF (sparse es) x y = sumList (es.map fun e => e.bf x y) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [sparse, sparseBF_append, sparseBF_entries, ih, sumList_cons,
          List.map_cons]

end

end Stiffness
