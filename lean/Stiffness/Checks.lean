/-
  Stiffness.Checks — executable self-checks on concrete rational models,
  mirroring the kernel's selftest:

  * duplicate dofs on the same global position are summed;
  * empty partitions contribute nothing;
  * stiffness coefficients that cancel exactly drop to zero and may be
    removed without changing the bilinear form;
  * reversing every element leaves the global bilinear form unchanged.
-/
import Stiffness.Bilinear
import Stiffness.Reversal
import Stiffness.Rat

namespace Stiffness

/-- Two-node bar element with stiffness `k`: local dofs `0, 1` map to
    global nodes `a, b`; local matrix `[[k, -k], [-k, k]]`. -/
def barElem (a b : Nat) (k : Rat) : Elem Rat where
  n := 2
  K := fun i j => if i = j then k else -k
  g := fun i => if i = 0 then a else b

/-- Assembled `(u, v)` table of a small model, for `#eval`. -/
def table (es : List (Elem Rat)) (D : Nat) : List (List (Nat × Nat × Rat)) :=
  listOfTo D fun u => listOfTo D fun v => (u, v, asmVal (sparse es) u v)

-- 1. duplicate dofs: two elements on the same global pair sum;
--    a self-loop (both local dofs on one global dof) cancels to zero.
example : asmVal (sparse [barElem 0 1 2, barElem 0 1 3]) 0 1 = -5 := by
  native_decide
example : asmVal (sparse [barElem 0 1 2, barElem 0 1 3]) 0 0 = 5 := by
  native_decide
example : asmVal (sparse [barElem 2 2 7]) 2 2 = 0 := by
  native_decide

-- 2. partitions with no elements contribute nothing.
example :
    sumList ([[], [barElem 0 1 2], []].map fun p => dense p 0 1)
      = dense [barElem 0 1 2] 0 1 := by
  native_decide
example :
    asmVal (sparse ([[barElem 0 1 2], [], [barElem 1 2 3]].flatten)) 1 2
      = sumList ([[barElem 0 1 2], [], [barElem 1 2 3]].map fun p => dense p 1 2) := by
  native_decide

-- 3. stiffness coefficients that cancel exactly sum to zero; dropping
--    zero-coefficient entries preserves the bilinear form.
example : asmVal (sparse [barElem 0 1 (3/2 : Rat), barElem 0 1 (-3/2 : Rat)]) 0 1 = 0 := by
  native_decide
example :
    keepIf (fun t => decide (t.2.2 ≠ 0)) [(0, 1, (0 : Rat)), (0, 0, 2)]
      = [(0, 0, 2)] := by
  native_decide
example (x y : Nat → Rat) :
    sparseBF (keepIf (fun t => decide (t.2.2 ≠ 0))
      [(0, 1, (0 : Rat)), (0, 0, 2)]) x y
      = sparseBF [(0, 1, (0 : Rat)), (0, 0, 2)] x y := by
  apply sparseBF_keepIf
  intro t _ hp
  exact Decidable.of_not_not (of_decide_eq_false hp)

-- 4. reversal: the reversed model has the same global bilinear form.
example :
    sparseBF (sparse [barElem 0 1 2, barElem 1 2 3]) (fun i => i) (fun _ => 1)
      = sparseBF (sparse [barElem 1 0 2, barElem 2 1 3]) (fun i => i) (fun _ => 1) := by
  native_decide

-- sanity: the assembled 3×3 table of a two-bar chain
#eval table [barElem 0 1 2, barElem 1 2 3] 3

end Stiffness
