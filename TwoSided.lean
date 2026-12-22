import Central
open Real Set Filter Topology
noncomputable section
namespace Cone.Barrier
open Coercive

theorem bounds_for_solution {L b γ : ℝ} {f v : ℝ → ℝ}
    (hl : L < π/2) (hc : -1/20 ≤ cos (2*L))
    (hb : 0 < b) (hu : b ≤ 3/5) (hg : -2 < γ) (gn : γ < -4/3)
    (rel : b*(1-γ/2)=1) (sol : Solves L b γ f v)
    (coef : ∀ x ∈ arc, B (b,L) x ∈ Ioo (1/2) 5) :
    ∀ x ∈ Icc 0 L, 1/4*psi L x^b ≤ f x ∧ f x ≤ 2*psi L x^b := by
  have lam : b*(b+6) ≤ 4 := by nlinarith
  have neg : γ ≤ 0 := by linarith
  have hk : 0 ≤ -γ/2 := by linarith
  have rhs : ∀ x ∈ Ioo 0 L, ∀ A : ℝ, 0 < A →
      -γ/2*(test L b A x)^(γ-1) = (-γ/2*A^(γ-1))*psi L x^(b-2) := by
    intro x hx A ha
    have ps := psi_pos hl (Ioo_subset_Ico_self hx)
    unfold test
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg ps.le _),← Real.rpow_mul ps.le,
      show b*(γ-1)=b-2 by linear_combination -2*rel,mul_assoc]
  have l : (4:ℝ) ≤ (1/4:ℝ)^(γ-1) := by
    have q := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/4) (by norm_num)
      (by linarith : γ-1 ≤ -1)
    norm_num at q
    exact q
  have r : (2:ℝ)^(γ-1) ≤ 1/2 := by
    have q := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by linarith : γ-1 ≤ -1)
    norm_num at q ⊢
    exact q
  have zero : ∀ A, test L b A L = 0 := by simp [test,psi,Real.zero_rpow hb.ne']
  have lo : ∀ x ∈ Icc 0 L, test L b (1/4) x-f x ≤ 0*w x := by
    apply semilinear hl hc le_rfl hk neg lam (test_arc hl hb (by norm_num)) sol.1
    · simp [zero,sol.2.1]
    · intro x hx
      refine ⟨_,test_flux hl hx,?_⟩
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (bounds hl hc (Ioo_subset_Icc_self hx)).1)
      rw [rhs x hx _ (by norm_num),mul_right_comm (1/4:ℝ)]
      have p0 := Real.rpow_nonneg (psi_pos hl (Ioo_subset_Ico_self hx)).le (b-2)
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ p0
      linarith [(coef x ⟨hx.1.le,(hx.2.trans hl).le⟩).2,mul_le_mul_of_nonneg_left l hk]
    exact fun x hx => ⟨_,sol.2.2 x hx,le_rfl⟩
  have hi : ∀ x ∈ Icc 0 L, f x-test L b 2 x ≤ 0*w x := by
    apply semilinear hl hc le_rfl hk neg lam sol.1 (test_arc hl hb (by norm_num))
    · simp [zero,sol.2.1]
    · exact fun x hx => ⟨_,sol.2.2 x hx,le_rfl⟩
    intro x hx
    refine ⟨_,test_flux hl hx,?_⟩
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (bounds hl hc (Ioo_subset_Icc_self hx)).1)
    rw [rhs x hx _ (by norm_num),mul_right_comm (2:ℝ)]
    have p0 := Real.rpow_nonneg (psi_pos hl (Ioo_subset_Ico_self hx)).le (b-2)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ p0
    linarith [(coef x ⟨hx.1.le,(hx.2.trans hl).le⟩).1,mul_le_mul_of_nonneg_left r hk]
  intro x hx
  simpa only [zero_mul,sub_nonpos,test] using And.intro (lo x hx) (hi x hx)
end Cone.Barrier
#print axioms Cone.Barrier.bounds_for_solution
