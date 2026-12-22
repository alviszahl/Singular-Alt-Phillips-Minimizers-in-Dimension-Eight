import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TransportDefs
import Mathlib.Analysis.Calculus.LHopital
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Window
open Cal

open scoped NNReal

theorem affineSmall {U : Set E8} {X : Vec} (h : testField U X) :
    ∃ K : ℝ≥0, LipschitzWith K X ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ‖t‖₊ * K < 1 ∧ Function.Bijective (fun y => y + t • X y) := by
  obtain ⟨M,hm⟩ := (h.2.1.fderiv ℝ).exists_bound_of_continuous
    (h.1.continuous_fderiv (by simp))
  let K := Real.toNNReal M
  have l : LipschitzWith K X := lipschitzWith_of_nnnorm_fderiv_le
    (h.1.differentiable (by simp)) fun x => (hm x).trans (Real.le_coe_toNNReal M)
  refine ⟨K,l,?_⟩
  have c : Continuous (fun t : ℝ => ‖t‖₊ * K) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds
    (show ‖(0:ℝ)‖₊ * K < 1 by simp))] with t ht
  change ‖t‖₊ * K < 1 at ht
  have con (y : E8) : ContractingWith (‖t‖₊ * K) (fun x => y - t • X x) := by
    refine ⟨ht,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [dist_sub_left,dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,
      NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (l.dist_le_mul x z) (norm_nonneg _)
  refine ⟨ht,?_,?_⟩
  · intro x z eq
    change x + t • X x = z + t • X z at eq
    apply (con (x + t • X x)).fixedPoint_unique'
    · exact add_sub_cancel_right _ _
    · change x + t • X x - t • X z = z
      rw [eq,add_sub_cancel_right]
  · intro y
    refine ⟨(con y).fixedPoint _,?_⟩
    exact (sub_eq_iff_eq_add.mp (con y).fixedPoint_isFixedPt).symm

theorem trTaylor {E : ℝ → ℝ} (h : AnalyticAt ℝ E 0) :
    Tendsto (fun t => 2*(E t-E 0-deriv E 0*t)/t^2) (𝓝[≠] 0)
        (𝓝 (deriv (deriv E) 0)) := by
  have a : ∀ᶠ t in 𝓝[≠] (0:ℝ), HasDerivAt
      (fun t => 2*(E t-E 0-deriv E 0*t)) (2*(deriv E t-deriv E 0)) t := by
    filter_upwards [h.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t ht
    simpa using (((ht.differentiableAt.hasDerivAt.sub_const (E 0)).sub
      ((hasDerivAt_id' t).const_mul (deriv E 0))).const_mul 2)
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => 2*(deriv E t-deriv E 0))
    (g' := fun t => 2*t) a (Eventually.of_forall fun t => ?_) ?_ ?_ ?_ ?_
  · simpa using (hasDerivAt_id' t).pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · have c : ContinuousAt (fun t => 2*(E t-E 0-deriv E 0*t)) 0 := by
      have := h.continuousAt
      fun_prop
    simpa using c.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  · simpa using (continuousAt_id.pow 2).continuousWithinAt (x := (0:ℝ)) (s := {0}ᶜ) |>.tendsto
  · simpa [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0),div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp h.deriv.differentiableAt.hasDerivAt
