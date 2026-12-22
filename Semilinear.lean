import Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real Set Filter Topology
noncomputable section
namespace Cone.Coercive

structure ClassicalArc (L : ℝ) (f v : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 L)
  slope : ContinuousOn v (Ico 0 L)
  positive : ∀ t ∈ Ioo 0 L, 0 < f t
  diff : ∀ t ∈ Ioo 0 L, HasDerivAt f (v t) t

theorem semilinear {L M k γ lam : ℝ} {f v g u : ℝ → ℝ}
    (hL : L < π/2) (hc : -1/20 ≤ cos (2*L)) (m : 0 ≤ M)
    (hk : 0 ≤ k) (hg : γ ≤ 0) (hl : lam ≤ 4)
    (a : ClassicalArc L f v) (b : ClassicalArc L g u)
    (edge : f L-g L ≤ M*w L)
    (lo : ∀ x ∈ Ioo 0 L, ∃ d, HasDerivAt (fun t => p t*v t) d x ∧
      -p x*(lam*f x+k*f x^(γ-1)) ≤ d)
    (hi : ∀ x ∈ Ioo 0 L, ∃ d, HasDerivAt (fun t => p t*u t) d x ∧
      d ≤ -p x*(lam*g x+k*g x^(γ-1))) :
    ∀ x ∈ Icc 0 L, f x-g x ≤ M*w x := by
  apply ratio_bound (f:=fun t => f t-g t) (v:=fun t => v t-u t)
    hL hc m (a.cont.sub b.cont) (a.slope.sub b.slope) edge
    (fun x hx => (a.diff x hx).sub (b.diff x hx))
  intro x hx pos
  obtain ⟨r,dr,hr⟩ := lo x hx
  obtain ⟨s,ds,hs⟩ := hi x hx
  have pp := (bounds hL hc (Ioo_subset_Icc_self hx)).1
  have pr := Real.rpow_le_rpow_of_nonpos (b.positive x hx) (sub_pos.mp pos).le
    (by linarith : γ-1 ≤ 0)
  refine ⟨r-s,?_,?_⟩
  · simp_rw [mul_sub]
    exact dr.sub ds
  · linarith only [hr,hs,mul_le_mul_of_nonneg_left pr (mul_nonneg pp hk),
      mul_le_mul_of_nonneg_right hl (mul_nonneg pp pos.le)]
end Cone.Coercive
#print axioms Cone.Coercive.semilinear
