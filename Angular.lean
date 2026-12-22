import Minimum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Cone.Angular

/-- Extended fixed-domain potential. Nonpositive values cost infinity. -/
def V (γ t : ℝ) : ℝ≥0∞ := (ENNReal.ofReal t)^γ

theorem midpoint (γ : ℝ) (hg : γ < 0) (x y : ℝ) :
    2 * V γ ((x+y)/2) ≤ V γ x + V γ y := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · let z := (x+y)/2
      have hz : 0 < z := by unfold z; positivity
      have h : (z*z)^γ ≤ (x*y)^γ :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hx hy) (by unfold z; nlinarith [sq_nonneg (x-y)]) hg.le
      rw [Real.mul_rpow hz.le hz.le,Real.mul_rpow hx.le hy.le] at h
      have q : 2*z^γ ≤ x^γ+y^γ := by
        have h1 := Real.rpow_pos_of_pos hx γ
        have h2 := Real.rpow_pos_of_pos hy γ
        nlinarith [sq_nonneg (x^γ-y^γ),Real.rpow_pos_of_pos hz γ]
      have k := ENNReal.ofReal_le_ofReal q
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_add
        (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)] at k
      unfold V
      rw [ENNReal.ofReal_rpow_of_pos hx,ENNReal.ofReal_rpow_of_pos hy,
        ENNReal.ofReal_rpow_of_pos hz]
      simpa [z] using k
    · simp [V,ENNReal.ofReal_of_nonpos (le_of_not_gt hy),ENNReal.zero_rpow_of_neg hg]
  · simp [V,ENNReal.ofReal_of_nonpos (le_of_not_gt hx),ENNReal.zero_rpow_of_neg hg]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
abbrev L2 (μ : Measure X) := Lp ℝ 2 μ

def cost (γ : ℝ) (f : L2 μ) := ∫⁻ x, V γ (f x) ∂μ

theorem vm (γ : ℝ) (f : L2 μ) : Measurable (fun x => V γ (f x)) :=
  (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).measurable.comp
    (Lp.stronglyMeasurable f).measurable

theorem positivity_ae {γ : ℝ} (hg : γ < 0) {f : L2 μ} (h : cost γ f ≠ ⊤) :
    ∀ᵐ x ∂μ, 0 < f x := by
  filter_upwards [ae_lt_top (vm γ f) h] with x hx
  by_contra! hn
  simp [V,ENNReal.ofReal_of_nonpos hn,ENNReal.zero_rpow_of_neg hg] at hx

theorem mid_cost {γ : ℝ} (hg : γ < 0) (f g : L2 μ) :
    2 * cost γ ((1/2:ℝ) • (f+g)) ≤ cost γ f + cost γ g := by
  unfold cost
  rw [← lintegral_const_mul _ (vm γ _),← lintegral_add_left (vm γ f)]
  apply lintegral_mono_ae
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (f+g),Lp.coeFn_add f g] with x hs ha
  simp only [hs,Pi.smul_apply,smul_eq_mul,ha,Pi.add_apply]
  rw [show (1/2:ℝ)*(f x+g x)=(f x+g x)/2 by ring]
  exact midpoint γ hg _ _

theorem closed_cost {γ : ℝ} {f : ℕ → L2 μ} {u : L2 μ}
    (hf : Tendsto f atTop (𝓝 u)) {a : ℕ → ℝ} {b : ℝ}
    (ha : Tendsto a atTop (𝓝 b)) (bound : ∀ n, cost γ (f n) ≤ ENNReal.ofReal (a n)) :
    cost γ u ≤ ENNReal.ofReal b := by
  obtain ⟨σ,hs,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have t := (ENNReal.continuous_ofReal.tendsto b).comp (ha.comp hs.tendsto_atTop)
  calc
    cost γ u ≤ ∫⁻ x, liminf (fun n => V γ (f (σ n) x)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hσ] with x hx
      have cv : Continuous (V γ) := ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
      exact ((cv.continuousAt.tendsto.comp hx).liminf_eq).symm.le
    _ ≤ liminf (fun n => cost γ (f (σ n))) atTop :=
      lintegral_liminf_le (fun n => vm γ (f (σ n)))
    _ ≤ _ := (liminf_le_liminf (u := fun n => cost γ (f (σ n)))
      (v := ENNReal.ofReal ∘ a ∘ σ) (Eventually.of_forall fun n => bound (σ n))).trans_eq
        t.liminf_eq
end Cone.Angular
