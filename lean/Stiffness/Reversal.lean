/-
  Stiffness.Reversal — reversing an element's local dof numbering (and
  moving the coefficients and the local→global map accordingly) leaves
  the global bilinear form unchanged.
-/
import Stiffness.Assembly

namespace Stiffness

variable {α : Type u} [Add α] [Mul α] [Zero α] [Laws α]

/-- The reversed element: local dof `i` becomes local dof `n-1-i`; the
    coefficients and the local→global map move along with the numbering. -/
def Elem.reverse (e : Elem α) : Elem α where
  n := e.n
  K := fun i j => e.K (e.n - 1 - i) (e.n - 1 - j)
  g := fun i => e.g (e.n - 1 - i)

/-- **Reversal invariance**: an element whose local numbering is reversed,
    with coefficients moved accordingly, contributes the same global
    bilinear form. -/
theorem Elem.bf_reverse (e : Elem α) (x y : Nat → α) :
    e.reverse.bf x y = e.bf x y := by
  show sumTo e.n (fun i => sumTo e.n (fun j =>
         e.K (e.n - 1 - i) (e.n - 1 - j) * x (e.g (e.n - 1 - i)) * y (e.g (e.n - 1 - j))))
     = sumTo e.n (fun i => sumTo e.n (fun j => e.K i j * x (e.g i) * y (e.g j)))
  have hin : ∀ i : Nat,
      sumTo e.n (fun j =>
        e.K (e.n - 1 - i) (e.n - 1 - j) * x (e.g (e.n - 1 - i)) * y (e.g (e.n - 1 - j)))
      = sumTo e.n (fun j =>
        e.K (e.n - 1 - i) j * x (e.g (e.n - 1 - i)) * y (e.g j)) := by
    intro i
    exact sumTo_rev e.n
      (fun j => e.K (e.n - 1 - i) j * x (e.g (e.n - 1 - i)) * y (e.g j))
  rw [sumTo_congr (fun i _ => hin i)]
  exact sumTo_rev e.n
    (fun i => sumTo e.n (fun j => e.K i j * x (e.g i) * y (e.g j)))

/-- Reversing every element's local numbering leaves the whole model's
    global bilinear form unchanged. -/
theorem bf_reverse_all (es : List (Elem α)) (x y : Nat → α) :
    sumList ((es.map Elem.reverse).map fun e => e.bf x y)
      = sumList (es.map fun e => e.bf x y) := by
  rw [List.map_map]
  apply sumList_congr
  intro e _
  exact Elem.bf_reverse e x y

/-- The sparse table assembled from reversed elements has the same global
    bilinear form as the one assembled from the original elements. -/
theorem sparseBF_reverse_all (es : List (Elem α)) (x y : Nat → α) :
    sparseBF (sparse (es.map Elem.reverse)) x y = sparseBF (sparse es) x y := by
  rw [sparseBF_sparse, sparseBF_sparse, bf_reverse_all]

end Stiffness
