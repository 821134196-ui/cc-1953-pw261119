/-
  Stiffness.Rat — the rational numbers satisfy the assembly laws, so every
  theorem in this library applies to rational stiffness matrices.
-/
import Stiffness.Core

namespace Stiffness

instance : Laws Rat where
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  zero_mul := Rat.zero_mul
  mul_zero := Rat.mul_zero
  right_distrib := Rat.add_mul

end Stiffness
