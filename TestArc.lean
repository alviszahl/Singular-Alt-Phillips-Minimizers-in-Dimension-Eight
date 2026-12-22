import Semilinear
import Barrier
open Real Set Filter Topology
noncomputable section
namespace Cone.Barrier
open Coercive

theorem psi_pos {L t : ℝ} (hl : L < π/2) (ht : t ∈ Ico 0 L) : 0 < psi L t :=
  sub_pos.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith)
    (by linarith [ht.2]))

theorem test_arc {L b A : ℝ} (hl : L < π/2) (hb : 0 < b) (ha : 0 < A) :
    ClassicalArc L (test L b A) (testD L b A) := by
  have cp : Continuous (psi L) := by unfold psi; fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · exact (continuous_const.mul ((Real.continuous_rpow_const hb.le).comp cp)).continuousOn
  · intro x hx
    have e := (psi_pos hl hx).ne'
    unfold testD
    apply ContinuousAt.continuousWithinAt
    have r : ContinuousAt (fun t : ℝ => -2*sin (2*t)*b) x := by fun_prop
    exact continuousAt_const.mul (r.mul (cp.continuousAt.rpow_const (.inl e)))
  · intro x hx
    exact mul_pos ha (Real.rpow_pos_of_pos (psi_pos hl (Ioo_subset_Ico_self hx)) _)
  intro x hx
  have s := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
  have c := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith [hx.1,pi_pos],hx.2.trans hl⟩
  exact (testEq L x b A s.ne' c.ne' (psi_pos hl (Ioo_subset_Ico_self hx))).1

theorem test_flux {L b A x : ℝ} (hl : L < π/2) (hx : x ∈ Ioo 0 L) :
    HasDerivAt (fun t => p t*testD L b A t)
      (-p x*(b*(b+6)*test L b A x + A*psi L x^(b-2)*B (b,L) x)) x := by
  have s := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
  have c := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith [hx.1,pi_pos],hx.2.trans hl⟩
  have h := psi_pos hl (Ioo_subset_Ico_self hx)
  obtain ⟨hd,he,_⟩ := eigen L x s.ne' c.ne'
  change HasDerivAt (psi L) _ x at hd
  have dt : DifferentiableAt ℝ (testD L b A) x :=
    (((he.mul_const b).mul (hd.rpow_const (p:=b-1) (.inl h.ne'))).const_mul A).differentiableAt
  have arg : HasDerivAt (fun t : ℝ => 2*t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have dp : HasDerivAt p (p x*(3*(cos x/sin x-sin x/cos x))) x := by
    unfold p
    convert (arg.sin.pow 3).div_const 8 using 1
    norm_num
    rw [sin_two_mul,cos_two_mul']
    field_simp
  convert dp.mul dt.hasDerivAt using 1
  linear_combination p x*(testEq L x b A s.ne' c.ne' h).2
end Cone.Barrier
#print axioms Cone.Barrier.test_flux
#print axioms Cone.Barrier.test_arc
