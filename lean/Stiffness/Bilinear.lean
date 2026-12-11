/-
  Stiffness.Bilinear — the assembled sparse table, seen through the global
  bilinear form, is exactly the dense specification.  This is where
  distributivity is used: coefficients landing on the same global position
  factor out of the finite sum.
-/
import Stiffness.Assembly

namespace Stiffness

variable {α : Type u} [Add α] [Mul α] [Zero α] [Laws α]

/-- All triples in the list land inside the `D × D` global grid. -/
def CoordsBounded (L : List (Nat × Nat × α)) (D : Nat) : Prop :=
  ∀ t ∈ L, t.1 < D ∧ t.2.1 < D

/-- The bilinear form of a sparse entry list equals the bilinear form of
    its assembled (merged) table: `Σ_L w·x u·y v = Σ_u Σ_v (Σ_{(u,v,w)∈L} w)·x u·y v`. -/
theorem sparseBF_eq_dense_form (D : Nat) (L : List (Nat × Nat × α))
    (hb : CoordsBounded L D) (x y : Nat → α) :
    sparseBF L x y
      = sumTo D (fun u => sumTo D (fun v => asmVal L u v * x u * y v)) := by
  induction L with
  | nil =>
    have h0 : sparseBF ([] : List (Nat × Nat × α)) x y = 0 := rfl
    rw [h0]
    symm
    apply sumTo_eq_zero_of_forall; intro u _
    apply sumTo_eq_zero_of_forall; intro v _
    show (0 : α) * x u * y v = 0
    rw [Laws.zero_mul, Laws.zero_mul]
  | cons t L ih =>
    have hbL : CoordsBounded L D := fun s hs => hb s (List.mem_cons_of_mem _ hs)
    have hbt := hb t (List.mem_cons_self)
    have ih' := ih hbL
    have lhs : sparseBF (t :: L) x y
             = t.2.2 * x t.1 * y t.2.1 + sparseBF L x y := rfl
    rw [lhs, ih']
    have hasm : ∀ u v, asmVal (t :: L) u v = sel t u v + asmVal L u v :=
      fun u v => rfl
    have step : ∀ u v, asmVal (t :: L) u v * x u * y v
        = sel t u v * x u * y v + asmVal L u v * x u * y v := by
      intro u v
      rw [hasm, Laws.right_distrib, Laws.right_distrib]
    rw [sumTo_congr (fun u _ => sumTo_congr (fun v _ => step u v))]
    rw [sumTo_congr (fun u _ => sumTo_add D
          (fun v => sel t u v * x u * y v) (fun v => asmVal L u v * x u * y v))]
    rw [sumTo_add]
    have hsing : sumTo D (fun u => sumTo D (fun v => sel t u v * x u * y v))
               = t.2.2 * x t.1 * y t.2.1 := by
      have hite : ∀ u v, sel t u v * x u * y v
          = (if t.1 = u ∧ t.2.1 = v then t.2.2 * x u * y v else 0) := by
        intro u v
        unfold sel
        by_cases h : t.1 = u ∧ t.2.1 = v
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, Laws.zero_mul, Laws.zero_mul]
      rw [sumTo_congr (fun u _ => sumTo_congr (fun v _ => hite u v))]
      have hinner : ∀ u,
          sumTo D (fun v =>
            if t.1 = u ∧ t.2.1 = v then t.2.2 * x u * y v else 0)
          = (if u = t.1 then t.2.2 * x u * y t.2.1 else 0) := by
        intro u
        by_cases hu : u = t.1
        · subst hu
          have heq : ∀ v,
              (if t.1 = t.1 ∧ t.2.1 = v then t.2.2 * x t.1 * y v else 0)
              = (if v = t.2.1 then t.2.2 * x t.1 * y v else 0) := by
            intro v
            by_cases hv : v = t.2.1
            · rw [if_pos ⟨rfl, hv.symm⟩, if_pos hv]
            · rw [if_neg (fun h => hv h.2.symm), if_neg hv]
          rw [sumTo_congr (fun v _ => heq v),
              sumTo_ite_singleton _ t.2.1 hbt.2, if_pos rfl]
        · rw [sumTo_eq_zero_of_forall (fun v _ => if_neg (fun h => hu h.1.symm)),
              if_neg hu]
      rw [sumTo_congr (fun u _ => hinner u)]
      exact sumTo_ite_singleton _ t.1 hbt.1
    rw [hsing]

/-- Entries scattered from bounded elements stay inside the grid. -/
theorem sparse_bounded {es : List (Elem α)} {D : Nat}
    (h : ∀ e ∈ es, ∀ i, i < e.n → e.g i < D) :
    CoordsBounded (sparse es) D := by
  induction es with
  | nil =>
    intro t ht
    simp only [sparse, List.not_mem_nil] at ht
  | cons e es ih =>
    intro t ht
    have ht' : t ∈ e.entries ++ sparse es := ht
    rw [List.mem_append] at ht'
    cases ht' with
    | inl hte =>
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_entries hte
      exact ⟨h e (List.mem_cons_self) i hi,
             h e (List.mem_cons_self) j hj⟩
    | inr hts =>
      exact ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')) t hts
where
  mem_entries {e : Elem α} {t : Nat × Nat × α} :
      t ∈ e.entries →
        ∃ i, i < e.n ∧ ∃ j, j < e.n ∧ t = (e.g i, e.g j, e.K i j) := by
    intro ht
    unfold Elem.entries at ht
    rw [List.mem_flatten] at ht
    obtain ⟨L, hL, htL⟩ := ht
    rw [mem_listOfTo] at hL
    obtain ⟨i, hi, rfl⟩ := hL
    rw [mem_listOfTo] at htL
    obtain ⟨j, hj, rfl⟩ := htL
    exact ⟨i, hi, j, hj, rfl⟩

/-- The dense global bilinear form over the first `D` global dofs. -/
def denseBF (es : List (Elem α)) (x y : Nat → α) (D : Nat) : α :=
  sumTo D (fun u => sumTo D (fun v => dense es u v * x u * y v))

/-- **Sparse assembly realizes the dense bilinear form**: probing the
    assembled sparse table with vectors `x`, `y` gives the dense global
    bilinear form. -/
theorem sparseBF_eq_denseBF (es : List (Elem α)) (x y : Nat → α) (D : Nat)
    (h : ∀ e ∈ es, ∀ i, i < e.n → e.g i < D) :
    sparseBF (sparse es) x y = denseBF es x y D := by
  rw [sparseBF_eq_dense_form D (sparse es) (sparse_bounded h) x y]
  unfold denseBF
  apply sumTo_congr; intro u _
  apply sumTo_congr; intro v _
  rw [sparse_eq_dense]

end Stiffness
