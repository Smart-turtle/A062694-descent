import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial identities used in the descent and binary-quartic argument

Each formula with denominators is stated after clearing them. The use
of the identities on individual curves is described in docs/algebra.md
and dual/README.md.
-/

namespace A062694
variable {K : Type*} [CommRing K]

theorem cover_identity (n a b x y z w : K)
    (hx : a*x^2 - b*y^2 = n*w^2)
    (hz : a*x^2 - a*b*z^2 = -n*w^2) :
    (a*b*x*y*z)^2 = (a*x^2)^3 - n^2*w^4*(a*x^2) := by
  have hy : b*y^2 = a*x^2 - n*w^2 := by linear_combination -hx
  have ht : a*b*z^2 = a*x^2 + n*w^2 := by linear_combination -hz
  calc
    _ = a*x^2 * (b*y^2) * (a*b*z^2) := by ring
    _ = _ := by rw [hy, ht]; ring

theorem root_translation (e u n : K) (he : e^3 = n^2*e) :
    (u+e)^3 - n^2*(u+e) = u^3 + 3*e*u^2 + (3*e^2-n^2)*u := by
  linear_combination he

theorem two_isogeny (A B u y : K) (hy : y^2 = u^3 + A*u^2 + B*u) :
    (y * (u^2 - B))^2 =
      u * (u^2+A*u+B)^3 - 2*A*u^2*(u^2+A*u+B)^2 +
      (A^2-4*B)*u^3*(u^2+A*u+B) := by
  linear_combination (u^2 - B)^2 * hy

theorem duplicate_coordinate (A B u y : K) (hy : y^2 = u^3 + A*u^2 + B*u) :
    (3*u^2 + 2*A*u + B)^2 - 4*y^2*(A+2*u) = (u^2-B)^2 := by
  linear_combination -4 * (A+2*u) * hy

theorem auxiliary_model (e n U : K) :
    (36*(U-2*e))^3 - 27*(16*(45*e^2-12*n^2))*(36*(U-2*e)) -
      27*(64*(594*e^3-216*e*n^2)) =
    216^2 * (U^3-6*e*U^2+(4*n^2-3*e^2)*U) := by
  ring

def invI (a b c d f : K) := 12*a*f - 3*b*d + c^2
def invJ (a b c d f : K) := 72*a*c*f - 27*a*d^2 - 27*b^2*f + 9*b*c*d - 2*c^3

/-- Norm of three times the cubic invariant of a binary quartic. -/
theorem cubic_norm (a b c d f : K) :
    (3*b^2 - 8*a*c)^3 - 3 * invI a b c d f * (3*b^2 - 8*a*c) * (4*a)^2 -
      invJ a b c d f * (4*a)^3 = 27*(b^3-4*a*b*c+8*a^2*d)^2 := by
  unfold invI invJ
  ring

/-- The determinant of the three coefficient rows of 18H.
The last column has entries 0, 0, -4. -/
theorem hessian_determinant (a b c d : K) :
    -4 * ((18*b^2-48*a*c)*(12*b) - (24*a)*(12*(b*c-6*a*d))) =
      -864 * (b^3-4*a*b*c+8*a^2*d) := by
  ring

#print axioms cover_identity
#print axioms root_translation
#print axioms two_isogeny
#print axioms duplicate_coordinate
#print axioms auxiliary_model
#print axioms cubic_norm
#print axioms hessian_determinant

end A062694
