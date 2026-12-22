import Existence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Filter Set Real
noncomputable section
namespace Cone.Angular

/-- Exponent and angle alone. The potential is infinite at nonpositive values
in this fixed-domain auxiliary problem. The inequality controls both components. -/
theorem angular_interval {γ L : ℝ} (hg : -2 < γ) (hu : γ < -4/3)
    (h : L ∈ Icc (π/4) (π/4+1/40)) :
    let β := 2/(2-γ)
    let lam := β*(β+6)
    ∃ u : Pair (arc L), u ∈ space L ∧ cost γ u.1 ≠ ⊤ ∧
      (∀ᵐ x ∂arc L, 0 < u.1 x) ∧
      ∀ v ∈ space L, cost γ v.1 ≠ ⊤ →
        J lam γ u + (1/10)*‖u-v‖^2 ≤ J lam γ v := by
  intro β lam
  have hl : 0 < L := by linarith [h.1,Real.pi_pos]
  have hp : 1 ≤ π/2 := by
    have a := Real.abs_sin_le_abs (x:=π/2)
    rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at a
    exact a
  have hL : L < π/2 := by linarith [h.2]
  have hc : -1/20 ≤ cos (2*L) := by
    have a := Real.abs_cos_sub_cos_le (2*L) (π/2)
    rw [cos_pi_div_two,sub_zero,abs_of_nonneg (by linarith [h.1] : 0 ≤ 2*L-π/2)] at a
    linarith [(abs_le.mp a).1,h.2]
  obtain ⟨u,⟨⟨gu,fu⟩,opt⟩,_⟩ := fixed_angle hg hu hl hL hc
  have neg : γ < 0 := by linarith
  refine ⟨u,gu,fu,positivity_ae neg fu,?_⟩
  intro v gv fv
  obtain ⟨fm,cmp⟩ := mid_finite neg fu fv
  have gm := (space L).smul_mem (1/2:ℝ) ((space L).add_mem gu gv)
  have o : J lam γ u ≤ J lam γ ((1/2:ℝ) • (u+v)) := opt _ ⟨gm,fm⟩
  have hd : 0 < 2-γ := by linarith
  have hb : 1/2 < β := (lt_div_iff₀ hd).mpr (by linarith)
  have hb' : β ≤ 3/5 := (div_le_iff₀ hd).mpr (by linarith)
  have q := q_bound (show lam ≤ 4 by unfold lam; nlinarith) (u-v)
    (weighted_poincare hl hL hc _ ((space L).sub_mem gu gv))
  unfold J at o ⊢
  simp only [Prod.smul_fst,Prod.fst_add] at o
  linarith only [q,o,cmp,quad_mid lam u v]
end Cone.Angular
#print axioms Cone.Angular.angular_interval
