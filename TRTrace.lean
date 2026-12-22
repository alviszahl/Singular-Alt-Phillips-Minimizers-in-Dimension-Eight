import TREnergy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open Real Set Filter Topology MeasureTheory Metric
open scoped NNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Window
open Cal

theorem trTrace {p : E8} {r : ℝ} (hr : 0 < r) {u v : R8} {g d : Vec}
    (f : H1 (ball p r) u g) (k : H1 (ball p r) v d)
    {S : Set E8} (c : IsCompact S) (s : S ⊆ ball p r)
    (e : ∀ x ∉ S, v x = u x)
    (dg : ∀ᵐ x ∂vol (ball p r), x ∉ S → d x = g x) :
    SameTrace (ball p r) u v g d := by
  obtain ⟨a,⟨pa,ar⟩,sub⟩ := exists_pos_lt_subset_ball hr c.isClosed s
  obtain ⟨b,ab,br⟩ := exists_between ar
  let χ : ContDiffBump p := ⟨a,b,pa,ab⟩
  apply (weak_iff measurableSet_ball _ _).mpr
  intro φ cp kp w
  let ψ : R8 := fun x => χ x * φ x
  have cq : ContDiff ℝ ∞ ψ := χ.contDiff.mul cp
  have kq : HasCompactSupport ψ := kp.mul_left
  have sq : tsupport ψ ⊆ ball p r := by
    apply Subset.trans _ (closedBall_subset_ball br)
    change tsupport ψ ⊆ closedBall p χ.rOut
    rw [← χ.tsupport_eq]
    exact closure_mono (Function.support_mul_subset_left _ _)
  have near (x : E8) (hx : x ∈ S) : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [isOpen_ball.mem_nhds (sub hx)] with y hy
    unfold ψ
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  rw [show (∫ x in ball p r, (v-u) x * fderiv ℝ φ x w) =
      (∫ x in ball p r, v x * fderiv ℝ ψ x w - u x * fderiv ℝ ψ x w) by
    apply integral_congr_ae
    filter_upwards with x
    by_cases xs : x ∈ S
    · rw [Pi.sub_apply,(near x xs).fderiv_eq,sub_mul]
    · simp [e x xs]]
  rw [show (∫ x in ball p r, φ x * ⟪(d-g) x,w⟫) =
      (∫ x in ball p r, ψ x * ⟪d x,w⟫ - ψ x * ⟪g x,w⟫) by
    apply integral_congr_ae
    filter_upwards [dg] with x hx
    by_cases xs : x ∈ S
    · rw [Pi.sub_apply,(near x xs).eq_of_nhds,inner_sub_left,mul_sub]
    · simp [hx xs]]
  haveI : IsFiniteMeasure (vol (ball p r)) := ⟨by simp [vol,measure_ball_lt_top]⟩
  have val {z : R8} {D : Vec} (m : H1 (ball p r) z D) :
      Integrable (fun x => z x * fderiv ℝ ψ x w) (vol (ball p r)) := by
    have h : Continuous (fun x => fderiv ℝ ψ x w) :=
      (cq.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (m.val_L2.integrable (by norm_num)).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      h (kq.fderiv_apply ℝ w)
  have grad {z : R8} {D : Vec} (m : H1 (ball p r) z D) :
      Integrable (fun x => ψ x * ⟪D x,w⟫) (vol (ball p r)) :=
    ((m.grad_L2.integrable (by norm_num)).inner_const w).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      cq.continuous kq
  rw [integral_sub (val k) (val f),integral_sub (grad k) (grad f),
    f.weak ψ cq kq sq w,k.weak ψ cq kq sq w]
  ring
