import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open MeasureTheory Filter Set Real
open scoped ENNReal
noncomputable section
namespace Cone.Angular
open Cone.Coercive

theorem arc_lt (L : ℝ) : ∀ᵐ x ∂arc L, x < L := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ x ∂volume.restrict (Ioc 0 L), x < L
  rw [ae_restrict_iff' measurableSet_Ioc]
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ L := by simp [ae_iff]
  filter_upwards [h] with x hx hmem
  exact lt_of_le_of_ne hmem.2 hx

theorem power_integral {L a : ℝ} (ha : -1 < a) :
    Integrable (fun x => (L-x)^a) (arc L) := by
  have i : IntervalIntegrable (fun x : ℝ => x^a) volume L 0 :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have j : IntervalIntegrable (fun x : ℝ => (L-x)^a) volume 0 L := by
    simpa using i.comp_sub_left L
  rw [arc,integrable_withDensity_iff md (fd L)]
  apply j.1.mono' (((measurable_const.sub measurable_id).pow_const a).mul md.ennreal_toReal).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h : 0 ≤ L-x := sub_nonneg.mpr hx.2
  have b : (density x).toReal ≤ 1 := by
    by_cases hp : 0 ≤ p x
    · rw [density,ENNReal.toReal_ofReal hp]
      unfold p
      have a := pow_le_pow_left₀ (show 0 ≤ |sin (2*x)| from abs_nonneg _) (Real.abs_sin_le_one (2*x)) 3
      have b := le_abs_self (sin (2*x)^3)
      rw [abs_pow] at b
      linarith
    · simp [density,ENNReal.ofReal_of_nonpos (le_of_not_ge hp)]
  simp only [id_eq]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h _) ENNReal.toReal_nonneg)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg h _) b

theorem power_lp {L a : ℝ} (ha : -1 < a*2) :
    MemLp (fun x => (L-x)^a) 2 (arc L) := by
  apply (memLp_two_iff_integrable_sq (f:=fun x : ℝ => (L-x)^a) ((measurable_const.sub measurable_id).pow_const a).aestronglyMeasurable).mpr
  apply (power_integral ha).congr
  filter_upwards [arc_lt L] with x hx
  rw [Real.rpow_mul (sub_nonneg.mpr hx.le),Real.rpow_two]

theorem finite_trial {γ β L : ℝ} (hb : 1/2 < β) (rel : β*γ=2*β-2) :
    ∃ u ∈ space L, cost γ u.1 ≠ ⊤ := by
  let f : ℝ → ℝ := fun x => (L-x)^β
  let v : ℝ → ℝ := fun x => (-1*β)*(L-x)^(β-1)
  have mf : MemLp f 2 (arc L) := power_lp (by linarith)
  have mv : MemLp v 2 (arc L) :=
    (power_lp (L:=L) (a:=β-1) (by linarith)).const_mul (-1*β)
  let u : Pair (arc L) := (mf.toLp f,mv.toLp v)
  have hu : u ∈ core L := by
    refine ⟨f,v,?_,?_,?_,mf.coeFn_toLp,mv.coeFn_toLp⟩
    · exact ((Real.continuous_rpow_const (by linarith : 0 ≤ β)).comp
        (continuous_const.sub continuous_id)).continuousOn
    · simp [f,Real.zero_rpow (by linarith : β ≠ 0)]
    · intro x hx
      exact ((hasDerivAt_id' x).const_sub L).rpow_const (.inl (sub_pos.mpr hx.2).ne')
  refine ⟨u,(core L).le_topologicalClosure hu,?_⟩
  have hi : Integrable (fun x => (L-x)^(β*γ)) (arc L) := power_integral (by linarith)
  have hpos : 0 ≤ᵐ[arc L] fun x => (L-x)^(β*γ) := by
    filter_upwards [arc_lt L] with x hx
    exact Real.rpow_nonneg (sub_nonneg.mpr hx.le) _
  have e : cost γ u.1 = ENNReal.ofReal (∫ x, (L-x)^(β*γ) ∂arc L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hpos]
    apply lintegral_congr_ae
    filter_upwards [arc_lt L,mf.coeFn_toLp] with x hx hh
    change V γ (mf.toLp f x) = _
    rw [hh,V,Real.rpow_mul (sub_nonneg.mpr hx.le),ENNReal.ofReal_rpow_of_pos
      (show 0 < f x from Real.rpow_pos_of_pos (sub_pos.mpr hx) _)]
  exact e ▸ ENNReal.ofReal_ne_top

/-- Existence at every allowed fixed angle for the actual angular weight. -/
theorem fixed_angle {γ L : ℝ} (hg : -2 < γ) (hu : γ < -4/3)
    (hl : 0 < L) (hL : L < π/2) (hc : -1/20 ≤ cos (2*L)) :
    let β := 2/(2-γ)
    ∃! u : Pair (arc L), (u ∈ space L ∧ cost γ u.1 ≠ ⊤) ∧
      ∀ v : Pair (arc L), (v ∈ space L ∧ cost γ v.1 ≠ ⊤) →
        J (β*(β+6)) γ u ≤ J (β*(β+6)) γ v := by
  intro β
  have hd : 0 < 2-γ := by linarith
  have hb : 1/2 < β := (lt_div_iff₀ hd).mpr (by linarith)
  have hb' : β ≤ 3/5 := (div_le_iff₀ hd).mpr (by linarith)
  have eq : β*γ=2*β-2 := by
    have a : β*(2-γ)=2 := div_mul_cancel₀ _ hd.ne'
    linarith
  exact graph_minimum (space L) (core L).isClosed_topologicalClosure
    (weighted_poincare hl hL hc) (by nlinarith) (by linarith) (finite_trial hb eq)
end Cone.Angular
#print axioms Cone.Angular.finite_trial
#print axioms Cone.Angular.fixed_angle
