import Polar
noncomputable section
namespace Cone.Rational

/-- Quantitative lower bound for n N·D after removing its boundary value.
A single second-order lower estimate for z' works throughout the phase. -/
theorem dot_bound {a x s t n z v P D H : ℝ}
    (ha : a^2 ≤ 1/100) (hy : a < x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (es : s^2=1-x^2) (et : t^2=1-a^2)
    (hn : 0 < n) (en : n^2=R a x) (hp : 0 ≤ P)
    (hh : 0 ≤ H) (hz : 0 < z)
    (low : x-a ≤ D*z) (high : z ≤ D*(x-a))
    (jet : 1-P*t*z-H*z^2 ≤ v) :
    -(P+H*D+7*D)*(x-a) ≤ (7/4)*(x-a)+(s*v-n)/z+P*(1-a^2) := by
  have y := sub_pos.mpr hy
  have tlo : 1/2 ≤ t := by nlinarith
  have thi : t ≤ 1 := by nlinarith [sq_nonneg a]
  have shi : s ≤ 1 := by nlinarith [sq_nonneg x]
  have sdiff : s-t ≤ x-a := by
    have l : -(x+a) ≤ 1/2 := by nlinarith [sq_nonneg (a+1/4)]
    have u : s^2-t^2 ≤ (x-a)/2 := by nlinarith [mul_le_mul_of_nonneg_left l y.le]
    by_contra! e
    have w := mul_lt_mul_of_pos_right e (show 0 < s+t by linarith)
    nlinarith
  have ns : n-s ≤ 7*(x-a)^2 := by
    have half := (norm_bounds ha (show x^2≤1 by nlinarith) hn en).1
    unfold R at en
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_right bad (show 0<n+s by linarith),
      mul_le_mul_of_nonneg_left half (sq_nonneg (x-a)),
      mul_nonneg hs (sq_nonneg (x-a)),sq_nonneg (x-a)]
  have mid : s*v-n ≥ -P*t*s*z-H*z^2-7*(x-a)^2 := by
    linarith only [mul_le_mul_of_nonneg_left jet hs, ns,
      mul_le_mul_of_nonneg_right shi (mul_nonneg hh (sq_nonneg z))]
  have tdiff : t*(s-t) ≤ x-a := by
    nlinarith [mul_le_mul_of_nonneg_left sdiff ht,mul_le_mul_of_nonneg_right thi y.le]
  have q : -(P+H*D+7*D)*(x-a)-P*(1-a^2) ≤ (s*v-n)/z := by
    apply (le_div_iff₀ hz).mpr
    linarith only [mid,mul_le_mul_of_nonneg_right tdiff (mul_nonneg hp hz.le),
      mul_le_mul_of_nonneg_right high (mul_nonneg hh hz.le),
      mul_le_mul_of_nonneg_right low y.le,congrArg (fun w => P*z*w) et]
  linarith

theorem jet_global {z v P t H : ℝ} (hz : 0 < z) (hv : 0 ≤ v)
    (hp : 0 ≤ P) (ht : 0 ≤ t) (hH : 0 ≤ H)
    (est : 1-2*P*t*z-H*z^2 ≤ v^2) :
    1-P*t*z-2*(H+P^2*t^2)*z^2 ≤ v := by
  have p := mul_nonneg (mul_nonneg hp ht) hz.le
  by_cases h : 1-P*t*z ≤ v
  · exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg hH
      (mul_nonneg (sq_nonneg P) (sq_nonneg t)))) (sq_nonneg z))).trans h
  · have d : 0 < 1-P*t*z-v := by linarith
    have m := mul_nonneg d.le (show 0 ≤ 1-P*t*z+v by linarith)
    by_cases a : 1/2 ≤ 1-P*t*z
    · have q := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-P*t*z+v by linarith) d.le
      nlinarith only [q,est,m]
    · nlinarith [sq_nonneg (P*t*z-1/2),mul_nonneg hH (sq_nonneg z)]
end Cone.Rational
#print axioms Cone.Rational.dot_bound
#print axioms Cone.Rational.jet_global
