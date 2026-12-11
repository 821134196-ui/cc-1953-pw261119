/-
  Stiffness.Core — finite sums over local dof indices and the algebraic
  laws the assembly theorems rely on.

  Everything is proved for an arbitrary coefficient type `α` satisfying
  `Laws` (an additive commutative monoid whose multiplication absorbs zero
  and right-distributes).  `Rat` is shown to be an instance in
  `Stiffness/Rat.lean`; the concrete self-checks in `Stiffness/Checks.lean`
  run on rational matrices.
-/
namespace Stiffness

/-- The algebraic laws the sparse assembly kernel relies on. -/
class Laws (α : Type u) [Add α] [Mul α] [Zero α] : Prop where
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a
  zero_mul : ∀ a : α, 0 * a = 0
  mul_zero : ∀ a : α, a * 0 = 0
  right_distrib : ∀ a b c : α, (a + b) * c = a * c + b * c

section Defs

variable {α : Type u} [Add α] [Zero α]

/-- Sum of a list of coefficients. -/
def sumList : List α → α
  | [] => 0
  | x :: xs => x + sumList xs

/-- `sumTo n f` is `f 0 + … + f (n-1)`: the finite sum over the local dof
    indices `0 … n-1`. -/
def sumTo : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

end Defs

/-- `listOfTo n f` is the list `[f 0, …, f (n-1)]`. -/
def listOfTo {β : Type v} : Nat → (Nat → β) → List β
  | 0, _ => []
  | n + 1, f => listOfTo n f ++ [f n]

/-- The sublist of entries kept by a boolean predicate. -/
def keepIf {β : Type v} (p : β → Bool) : List β → List β
  | [] => []
  | x :: xs => if p x then x :: keepIf p xs else keepIf p xs

section Lemmas

variable {α : Type u} [Add α] [Mul α] [Zero α] [Laws α]

@[simp] theorem sumList_nil : sumList ([] : List α) = 0 := rfl

@[simp] theorem sumList_cons (x : α) (xs : List α) :
    sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_append (l₁ l₂ : List α) :
    sumList (l₁ ++ l₂) = sumList l₁ + sumList l₂ := by
  induction l₁ with
  | nil => simp [Laws.zero_add]
  | cons x xs ih => simp [ih, Laws.add_assoc]

theorem sumList_congr {β : Type v} {l : List β} {f g : β → α}
    (h : ∀ a ∈ l, f a = g a) : sumList (l.map f) = sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList_cons]
    rw [h x (List.mem_cons_self),
        ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem sumList_map_const_zero {β : Type v} {l : List β} {f : β → α}
    (h : ∀ a ∈ l, f a = 0) : sumList (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList_cons, h x (List.mem_cons_self),
               Laws.zero_add]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Dropping entries whose image is zero does not change the sum — the
    algebraic content of "coefficients that cancel to zero may be dropped". -/
theorem sumList_map_keepIf {β : Type v} {p : β → Bool} {f : β → α} {l : List β}
    (h : ∀ a ∈ l, p a = false → f a = 0) :
    sumList ((keepIf p l).map f) = sumList (l.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun a ha hn => h a (List.mem_cons_of_mem _ ha) hn)
    simp only [keepIf]
    cases hpx : p x
    · simp [h x (List.mem_cons_self) hpx, ih', sumList_cons, Laws.zero_add]
    · simp [ih', sumList_cons]

@[simp] theorem sumTo_zero (f : Nat → α) : sumTo 0 f = 0 := rfl

@[simp] theorem sumTo_succ (n : Nat) (f : Nat → α) :
    sumTo (n + 1) f = sumTo n f + f n := rfl

theorem sumTo_congr {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_eq_zero_of_forall {n : Nat} {f : Nat → α} (h : ∀ i, i < n → f i = 0) :
    sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
               h n (Nat.lt_succ_self n), Laws.add_zero]

theorem add_swap (a b c d : α) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Laws.add_assoc, ← Laws.add_assoc b c d, Laws.add_comm b c,
      Laws.add_assoc c b d, ← Laws.add_assoc]

theorem sumTo_add (n : Nat) (f g : Nat → α) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [Laws.add_zero]
  | succ n ih =>
    simp only [sumTo_succ, ih]
    exact add_swap _ _ _ _

theorem sumTo_shift (n : Nat) (f : Nat → α) :
    f 0 + sumTo n (fun i => f (i + 1)) = sumTo n f + f n := by
  induction n with
  | zero => simp [sumTo, Laws.add_zero, Laws.zero_add]
  | succ n ih =>
    simp only [sumTo_succ]
    rw [← Laws.add_assoc, ih]

/-- Reindexing a finite sum by reversal leaves it unchanged.  This is the
    combinatorial heart of the element-reversal theorem. -/
theorem sumTo_rev (n : Nat) (f : Nat → α) :
    sumTo n (fun i => f (n - 1 - i)) = sumTo n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hshift := ih (fun j => f (j + 1))
    simp only [sumTo_succ]
    have h0 : n + 1 - 1 - n = 0 := by omega
    rw [h0]
    have hcongr : sumTo n (fun i => f (n + 1 - 1 - i))
                = sumTo n (fun i => f (n - 1 - i + 1)) := by
      apply sumTo_congr
      intro i hi
      have h : n + 1 - 1 - i = n - 1 - i + 1 := by omega
      rw [h]
    rw [hcongr, hshift, Laws.add_comm (sumTo n fun j => f (j + 1)) (f 0),
        sumTo_shift]

/-- A sum over an indicator that fires exactly once. -/
theorem sumTo_ite_singleton {n : Nat} (f : Nat → α) (c : Nat) (hc : c < n) :
    sumTo n (fun i => if i = c then f i else 0) = f c := by
  induction n with
  | zero => exact absurd hc (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [sumTo_succ]
    by_cases h : c = n
    · subst h
      rw [sumTo_eq_zero_of_forall (fun i hi => if_neg (Nat.ne_of_lt hi))]
      simp [Laws.zero_add]
    · have hlt : c < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) h
      rw [ih hlt]
      have hn : (if n = c then f n else 0) = 0 := if_neg (fun hn => h hn.symm)
      rw [hn, Laws.add_zero]

theorem flatten_append {β : Type v} (l₁ l₂ : List (List β)) :
    (l₁ ++ l₂).flatten = l₁.flatten ++ l₂.flatten := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [List.cons_append, List.flatten, ih, List.append_assoc]

theorem sumList_map_listOfTo {β : Type v} (n : Nat) (f : Nat → β) (g : β → α) :
    sumList ((listOfTo n f).map g) = sumTo n (fun i => g (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [listOfTo, List.map_append, List.map_cons, List.map_nil,
               sumList_append, ih, sumList_cons, sumList_nil, Laws.add_zero,
               sumTo_succ]

theorem sumList_map_flatten_listOfTo {β : Type v} (n : Nat) (L : Nat → List β)
    (g : β → α) :
    sumList (((listOfTo n L).flatten).map g)
      = sumTo n (fun i => sumList ((L i).map g)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [listOfTo, flatten_append, List.flatten, List.append_nil,
               List.map_append, sumList_append, ih, sumList_cons, sumList_nil,
               Laws.add_zero, sumTo_succ]

theorem mem_listOfTo {β : Type v} {n : Nat} {f : Nat → β} {x : β} :
    x ∈ listOfTo n f ↔ ∃ i, i < n ∧ f i = x := by
  induction n with
  | zero => simp [listOfTo]
  | succ n ih =>
    simp only [listOfTo, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · subst h; exact Or.inr rfl

end Lemmas

end Stiffness
