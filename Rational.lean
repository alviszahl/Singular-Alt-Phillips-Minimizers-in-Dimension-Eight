import Minimality
noncomputable section
namespace Cone.Rational
/-- x = cos(2θ), a = cos(2L), y = x-a. R is the square of the
normalizing denominator. G is the coefficient left after factoring out y. -/
def R (a x : ℝ) := 1-x^2 + (49/16)*(x-a)^2
def G (a x : ℝ) := 1/8 + (49/16)*((33/8)*(x-a)^2-2*a*(x-a))/R a x

theorem lower {a x : ℝ} (ha : a^2 ≤ 1/100) : 1/2 ≤ R a x ∧ 1/16 ≤ G a x := by
  have l : 1/2 ≤ R a x := by
    unfold R
    nlinarith [sq_nonneg (x-2*a),sq_nonneg (x-a)]
  refine ⟨l,?_⟩
  unfold G
  rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < R a x)]
  nlinarith [sq_nonneg (2*(x-a)-a/2),sq_nonneg (x-a)]

theorem norm_bounds {a x n : ℝ} (ha : a^2 ≤ 1/100) (hx : x^2 ≤ 1)
    (hn : 0 < n) (eq : n^2 = R a x) : 1/2 ≤ n ∧ n ≤ 3 := by
  have l := (lower (x:=x) ha).1
  have r : R a x ≤ 9 := by
    unfold R
    nlinarith [sq_nonneg (x+a),sq_nonneg x]
  constructor <;> nlinarith

/-- The scaled divergence X = ρ div N multiplied by n. -/
theorem divergence {a x n : ℝ} (hn : 0 < n) (eq : n^2 = R a x) :
    n*(7*((7/4)*(x-a)/n)-8*x/n-
      2*(1-x^2)*((49/16)*(x-a)-x)/n^3) = (x-a)*G a x-6*a := by
  unfold G
  rw [← eq]
  field_simp
  unfold R at eq
  linear_combination (2112*x-3136*a)*eq

theorem exterior {a x P ε b : ℝ} (ha : a^2 ≤ 1/100) (hx : x^2 ≤ 1)
    (side : x ≤ a) (an : a ≤ 0) (hp : 0 ≤ P)
    (balance : 6*a+ε*P*(1-a^2)=0) (he : 0 ≤ ε)
    (small : ε*(5+P*(2+P)) ≤ 1/32) (hb : b ≤ 3/5)
    : let V := P/(1-P*(x-a))
    (x-a)*G a x - 6*a + ε*((7/4)*(x-a)*(-5/2)-(1-x^2)*V) ≤ 0 ∧
    45/4 ≤ 15-25*b/4-8*x*V+(2-b)*(1-x^2)*V^2 := by
  intro V
  have hd : 1 ≤ 1-P*(x-a) := by nlinarith
  have hv : 0 ≤ V := div_nonneg hp (by linarith)
  have hvp : V ≤ P := div_le_self hp hd
  have rel : V*(1-P*(x-a))=P := div_mul_cancel₀ _ (by linarith)
  have id : P*(1-a^2)-(1-x^2)*V = (x-a)*V*(x+a-P*(1-a^2)) := by
    linear_combination (a^2-1)*rel
  have bound : -(2+P) ≤ x+a-P*(1-a^2) := by
    nlinarith [sq_nonneg (x+1),sq_nonneg (a+1),mul_nonneg hp (sq_nonneg a)]
  have t : -(P*(2+P)) ≤ V*(x+a-P*(1-a^2)) := by
    nlinarith [mul_le_mul_of_nonneg_left bound hv]
  have coef : 0 ≤ G a x + ε*(-35/8+V*(x+a-P*(1-a^2))) := by
    have l := (lower (x:=x) ha).2
    linarith [mul_le_mul_of_nonneg_left t he]
  constructor
  · have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr side) coef
    linarith [congrArg (fun r => ε*r) id]
  · have l := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2-b) (sub_nonneg.mpr hx)) (sq_nonneg V)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (side.trans an) hv]

theorem interior {a x n z ε κ M d e s P K : ℝ}
    (ha : a^2 ≤ 1/100) (side : a < x) (he : 0 ≤ ε)
    (balance : 6*a+ε*P*(1-a^2)=0)
    (small : ε*M ≤ 1/32)
    (bd : -M*(x-a) ≤ (7/4)*(x-a)*d+s*e+P*(1-a^2))
    (eq : (x-a)*G a x-6*a+ε*((7/4)*(x-a)*d+s*e) = n*z*K)
    (hn : 0 < n) (hz : 0 < z) (hk : n*z*κ ≤ (x-a)/32) : κ ≤ K := by
  have l := mul_le_mul_of_nonneg_left (lower (x:=x) ha).2 (sub_nonneg.mpr side.le)
  apply (mul_le_mul_iff_right₀ (mul_pos hn hz)).mp
  linarith [mul_le_mul_of_nonneg_left bd he,
    mul_le_mul_of_nonneg_right small (sub_nonneg.mpr side.le)]
end Cone.Rational
#print axioms Cone.Rational.lower
#print axioms Cone.Rational.divergence
#print axioms Cone.Rational.exterior
#print axioms Cone.Rational.interior
