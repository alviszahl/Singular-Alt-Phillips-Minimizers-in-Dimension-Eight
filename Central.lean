import TestArc
import OneSide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real Set Filter Topology
noncomputable section
namespace Cone.Barrier
open Coercive RealAnalysis

def Solves (L b γ : ℝ) (f v : ℝ → ℝ) : Prop :=
  ClassicalArc L f v ∧ f L = 0 ∧ ∀ x ∈ Ioo 0 L,
    HasDerivAt (fun t => p t*v t) (-p x*(b*(b+6)*f x+(-γ/2)*f x^(γ-1))) x

theorem central {b γ : ℝ} {f v : ℝ → ℝ} (hb : 0 < b) (hu : b ≤ 3/5)
    (hg : γ < 0) (rel : b*(1-γ/2)=1) (sol : Solves (π/4) b γ f v)
    {h : ℝ} (hh : h ∈ Ioo 0 (π/4)) :
    b * f (π/4-h)^(1-γ/2) ≤ h := by
  let A := (1/(2*b))^b
  have ha : 0 < A := by unfold A; positivity
  have hL : π/4 < π/2 := by linarith [pi_pos]
  have c : cos (2*(π/4)) = 0 := by rw [show 2*(π/4)=π/2 by ring,cos_pi_div_two]
  have hc : -1/20 ≤ cos (2*(π/4)) := by linarith
  have lam : b*(b+6) ≤ 4 := by nlinarith
  have eq : A^(γ-1) = A*(2*b)^2 := by
    rw [show γ-1=1+(γ-2) by ring,Real.rpow_add ha,Real.rpow_one]
    congr 1
    unfold A
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1/(2*b)),
      show b*(γ-2)= -(2:ℝ) by linear_combination -2*rel,
      Real.rpow_neg (by positivity),Real.rpow_two]
    field_simp
  have high : ∀ x ∈ Ioo 0 (π/4),
      A*psi (π/4) x^(b-2)*B (b,π/4) x ≥ -γ/2*(test (π/4) b A x)^(γ-1) := by
    intro x hx
    have ps := psi_pos hL (Ioo_subset_Ico_self hx)
    have be : 4*b*(1-b) ≤ B (b,π/4) x := by
      unfold B
      dsimp
      rw [c,sub_zero,show (-2*sin (2*x))^2=4*(1-cos (2*x)^2) by nlinarith [sin_sq_add_cos_sq (2*x)]]
      linarith only [center_barrier b (cos (2*x)) hb]
    unfold test
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg ps.le _),eq,← Real.rpow_mul ps.le,
      show b*(γ-1)=b-2 by linear_combination -2*rel]
    have id : -γ/2*(2*b)^2 = 4*b*(1-b) := by linear_combination 4*b*rel
    linarith only [mul_le_mul_of_nonneg_left (id.trans_le be)
      (mul_pos ha (Real.rpow_pos_of_pos ps (b-2))).le]
  have cmp : ∀ x ∈ Icc 0 (π/4), f x-test (π/4) b A x ≤ 0*w x := by
    apply semilinear hL hc le_rfl (by linarith : 0 ≤ -γ/2) hg.le lam sol.1 (test_arc hL hb ha)
    · simp [sol.2.1,test,psi,Real.zero_rpow hb.ne']
    · exact fun x hx => ⟨_,sol.2.2 x hx,le_rfl⟩
    intro x hx
    refine ⟨_,test_flux hL hx,?_⟩
    exact mul_le_mul_of_nonpos_left (add_le_add_right (high x hx) _)
      (neg_nonpos.mpr (bounds hL hc (Ioo_subset_Icc_self hx)).1)
  have x : π/4-h ∈ Ioo 0 (π/4) := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have cc := cmp _ (Ioo_subset_Icc_self x)
  rw [zero_mul,sub_nonpos] at cc
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sol.1.positive _ x).le cc
    (by linarith : 0 ≤ 1-γ/2)) hb.le)
  have ps := psi_pos hL (Ioo_subset_Ico_self x)
  unfold test A
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg ps.le _),
    ← Real.rpow_mul (by positivity : 0 ≤ 1/(2*b)),← Real.rpow_mul ps.le,rel,
    Real.rpow_one,Real.rpow_one,psi,c,sub_zero,show 2*(π/4-h)=π/2-2*h by ring,cos_pi_div_two_sub]
  field_simp
  linarith [Real.sin_le (by linarith [hh.1] : 0 ≤ 2*h)]
end Cone.Barrier
#print axioms Cone.Barrier.central
