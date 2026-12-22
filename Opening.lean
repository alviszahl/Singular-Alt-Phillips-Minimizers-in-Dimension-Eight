import TwoSided
import Nested
open Real Set Filter Topology
noncomputable section
namespace Cone.Barrier
open Coercive

theorem transformed_bounds {b γ y f : ℝ} (hb : 1/2 < b) (hu : b ≤ 3/5) (hg : -2 < γ)
    (gn : γ < -4/3) (rel : b*(1-γ/2)=1) (hy : 0 ≤ y)
    (cmp : 1/4*y^b ≤ f ∧ f ≤ 2*y^b) :
    y ≤ 32*(b*f^(1-γ/2)) ∧ b*f^(1-γ/2) ≤ 4*y := by
  have p : 0 ≤ 1-γ/2 := by linarith
  have b0 : 0 ≤ b := by linarith
  have h0 : 0 ≤ 1/4*y^b := by positivity
  have low := Real.rpow_le_rpow h0 cmp.1 p
  have high := Real.rpow_le_rpow (h0.trans cmp.1) cmp.2 p
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) (Real.rpow_nonneg hy _),
    ← Real.rpow_mul hy,rel,Real.rpow_one] at low
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hy _),
    ← Real.rpow_mul hy,rel,Real.rpow_one] at high
  have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/4) (by norm_num)
    (by linarith : 1-γ/2 ≤ 2)
  have g := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (by linarith : 1-γ/2 ≤ 2)
  rw [Real.rpow_two] at h g
  have l := (mul_le_mul_of_nonneg_right h hy).trans low
  have u := high.trans (mul_le_mul_of_nonneg_right g hy)
  constructor
  · linarith [mul_le_mul_of_nonneg_left l b0,mul_le_mul_of_nonneg_right hb.le hy]
  · linarith [mul_le_mul_of_nonneg_left u b0,mul_le_mul_of_nonneg_right hu hy]

theorem opening_modulus {L R b γ : ℝ} {f v g u : ℝ → ℝ}
    (l : 0 < L) (r : L < R) (hl : R < π/2) (hc : -1/20 ≤ cos (2*R))
    (hb : 0 < b) (hu : b ≤ 3/5) (hg : -2 < γ) (gn : γ < -4/3)
    (rel : b*(1-γ/2)=1) (a : Solves L b γ f v) (d : Solves R b γ g u)
    (coef : ∀ x ∈ arc, B (b,R) x ∈ Ioo (1/2) 5) :
    ∀ x ∈ Icc 0 L, 0 ≤ g x-f x ∧ g x-f x ≤ 16*(2*(R-L))^b := by
  have low : -1/20 ≤ cos (2*L) :=
    hc.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
  have bd := (bounds_for_solution hl hc hb hu hg gn rel d coef L ⟨l.le,r.le⟩).2
  have gl := d.1.positive L ⟨l,r⟩
  have z := Real.abs_cos_sub_cos_le (2*L) (2*R)
  rw [abs_of_nonpos (show 2*L-2*R ≤ 0 by linarith)] at z
  have p := psi_pos hl ⟨l.le,r⟩
  have le : psi R L ≤ 2*(R-L) := by unfold psi; linarith [(abs_le.mp z).2]
  have high := Real.rpow_le_rpow p.le le hb.le
  have wp : 1/2 ≤ w L := by
    have low' := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr (cos_le_one (2*L)))
    unfold w
    nlinarith
  intro x hx
  have wx : w x ≤ 4 := by unfold w; nlinarith [cos_le_one (2*x)]
  obtain ⟨hle,hge⟩ := nested l r (r.trans hl) low (by linarith) hb hu a d x hx
  have w0 : 0 < w L := by linarith
  refine ⟨sub_nonneg.mpr hle,hge.trans ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ w0]
  have pe := Real.rpow_nonneg (p.le.trans le) b
  linarith [mul_le_mul_of_nonneg_left wx gl.le,mul_le_mul_of_nonneg_right wp pe]
end Cone.Barrier
#print axioms Cone.Barrier.opening_modulus
#print axioms Cone.Barrier.transformed_bounds
