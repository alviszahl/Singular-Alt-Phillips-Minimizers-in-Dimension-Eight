import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Real Set MeasureTheory
namespace Cone.Coercive
noncomputable section
def p (x : ℝ) := (sin (2*x))^3 / 8
def w (x : ℝ) := 1+4*cos (2*x)-cos (2*x)^2
def j (x : ℝ) := (4-2*cos (2*x))*(-2*sin (2*x))
def q (x : ℝ) := 8+64*cos (2*x)-40*cos (2*x)^2

theorem derivs (x : ℝ) :
    HasDerivAt w (j x) x ∧ HasDerivAt (fun y => p y*j y) (-p x*q x) x := by
  have h : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2:ℝ)
  unfold w p j q
  constructor
  · convert (((h.cos.const_mul 4).const_add 1).sub (h.cos.pow 2)) using 1
    norm_num
    ring
  · convert (((h.sin.pow 3).div_const 8).mul
      (((h.cos.const_mul 2).const_sub 4).mul (h.sin.const_mul (-2)))) using 1
    norm_num
    have eq := congrArg (fun t : ℝ => sin (2*x)^3*t) (sin_sq_add_cos_sq (2*x))
    dsimp at eq
    linarith only [eq]

theorem bounds {L x : ℝ} (hL : L < π/2) (hc : -1/20 ≤ cos (2*L))
    (hx : x ∈ Icc 0 L) : 0 ≤ p x ∧ 0 < w x ∧ 5*w x ≤ q x := by
  have hn : 0 ≤ 2*x := by linarith [hx.1]
  have hm : 2*x ≤ 2*L := by linarith [hx.2]
  have hp : 2*L ≤ π := by linarith
  have hl := hc.trans (Real.cos_le_cos_of_nonneg_of_le_pi hn hp hm)
  have hu := cos_le_one (2*x)
  have aux := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hn (hm.trans hp)
  unfold w p q
  exact ⟨by positivity, by nlinarith, by nlinarith⟩

theorem coercive {L : ℝ} (hl : 0<L) (hL : L < π/2)
    (hc : -1/20 ≤ cos (2*L)) {f v : ℝ → ℝ}
    (df : ∀ x ∈ Icc 0 L, HasDerivAt f (v x) x)
    (cv : ContinuousOn v (Icc 0 L)) (zero : f L=0) :
    5*(∫ x in (0:ℝ)..L, p x*f x^2) ≤ ∫ x in (0:ℝ)..L, p x*v x^2 := by
  let F := fun x => p x*j x * f x^2 / w x
  let D := fun x => ((-p x*q x * f x^2+p x*j x*(2*f x*v x))*w x-
      p x*j x*f x^2*j x)/w x^2
  have nz : ∀ x ∈ Icc 0 L, w x ≠ 0 := fun _ hx => (bounds hL hc hx).2.1.ne'
  have cf : ContinuousOn f (Icc 0 L) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  have dc : ContinuousOn D (Icc 0 L) := by
    unfold D
    apply ContinuousOn.div
    · unfold p q j w
      fun_prop
    · unfold w
      fun_prop
    · exact fun x hx => pow_ne_zero 2 (nz x hx)
  have d : ∀ x ∈ Icc 0 L, HasDerivAt F (D x) x := by
    intro x hx
    unfold F D
    convert (((derivs x).2.mul ((df x hx).pow 2)).div (derivs x).1 (nz x hx)) using 1
    norm_num
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=L) (f:=F) (f':=D) (by rw [uIcc_of_le hl.le]; exact d)
    (dc.intervalIntegrable_of_Icc hl.le)
  have hzero : (∫ x in (0:ℝ)..L, D x) = 0 := by rw [eq]; simp [F,zero,p]
  have ci : ContinuousOn (fun x => p x*f x^2) (Icc 0 L) := by unfold p; fun_prop
  have cj : ContinuousOn (fun x => p x*v x^2) (Icc 0 L) := by unfold p; fun_prop
  have cmp := intervalIntegral.integral_mono_on (μ := volume) hl.le
    (((ci.intervalIntegrable_of_Icc hl.le).const_mul 5).add (dc.intervalIntegrable_of_Icc hl.le))
    (cj.intervalIntegrable_of_Icc hl.le) (by
      intro x hx
      obtain ⟨hp,hw,hq⟩ := bounds hL hc hx
      unfold D
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (sq_pos_of_pos hw)]
      have h1 := mul_nonneg hp (sq_nonneg (v x*w x-j x*f x))
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hp hw.le) (sq_nonneg (f x))) (sub_nonneg.mpr hq)
      linarith only [h1,h2])
  rw [intervalIntegral.integral_add ((ci.intervalIntegrable_of_Icc hl.le).const_mul 5)
    (dc.intervalIntegrable_of_Icc hl.le), intervalIntegral.integral_const_mul, hzero,add_zero] at cmp
  exact cmp
end
end Cone.Coercive
#print axioms Cone.Coercive.coercive
