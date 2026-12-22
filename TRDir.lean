import TREnergy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Bounded.Normed
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff BoundedContinuousFunction
noncomputable section
namespace Cone.Window
open Cal
namespace TRD
abbrev Op := E8 →L[ℝ] E8
abbrev Field := E8 →ᵇ Op
abbrev Scalar := E8 →ᵇ ℝ


def scale : Scalar →L[ℝ] Field :=
  ContinuousLinearMap.compLeftContinuousBounded E8
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Op))
def starOp : Op →L[ℝ] Op :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := by intros; simp
    cont := ContinuousLinearMap.adjoint.continuous }
def adj : Field →L[ℝ] Field := ContinuousLinearMap.compLeftContinuousBounded E8 starOp

def pair (g : Vec) (B : Field) (x : E8) := ⟪g x,B x (g x)⟫
variable {U : Set E8} {g : Vec}
theorem pair_le (B : Field) (x : E8) :
    ‖pair g B x‖ ≤ ‖B‖ * ‖g x‖^2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc,mul_comm ‖B‖,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((B x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm x) (norm_nonneg _))

theorem pi_int (mg : Measurable g) (ig : MemLp g 2 (vol U)) (B : Field) :
    Integrable (pair g B) (vol U) := by
  have ma := (show Continuous (fun p : Op × E8 => p.1 p.2) by fun_prop).measurable.comp
    (B.continuous.measurable.prodMk mg)
  apply (ig.norm.integrable_sq.const_mul ‖B‖).mono' ((show Continuous (fun p : E8 × E8 => ⟪p.1,p.2⟫) by fun_prop).measurable.comp (mg.prodMk ma)).aestronglyMeasurable
  exact ae_of_all _ (pair_le B)

def kinetic (mg : Measurable g) (ig : MemLp g 2 (vol U)) : Field →L[ℝ] ℝ := by
  let l : Field →ₗ[ℝ] ℝ := (LinearMap.mk (σ:=RingHom.id ℝ) (M:=Field) (M₂:=ℝ)
    (AddHom.mk (fun B => ∫ x in U, pair g B x)
    (by intro B C; rw [← integral_add (pi_int mg ig B) (pi_int mg ig C)]; simp [pair,inner_add_right]))
    (by intro t B; dsimp; simp [pair,real_inner_smul_right,integral_const_mul]))
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Field) (F := ℝ) l (∫ x in U, ‖g x‖^2) ?_
  ·
      intro B
      rw [mul_comm,← integral_const_mul]
      exact norm_integral_le_of_norm_le (ig.norm.integrable_sq.const_mul ‖B‖)
        (ae_of_all _ (pair_le B))

def pot {V : R8} (iv : Integrable V (vol U)) : Scalar →L[ℝ] ℝ :=
  LinearMap.mkContinuous (LinearMap.mk (σ:=RingHom.id ℝ) (M:=Scalar) (M₂:=ℝ)
    (AddHom.mk (fun J => ∫ x in U, V x * J x)
      (by
        intro B C
        have i (J : Scalar) : Integrable (fun x => V x * J x) (vol U) :=
          iv.mul_bdd J.continuous.measurable.aestronglyMeasurable (ae_of_all _ J.norm_coe_le_norm)
        simp only [BoundedContinuousFunction.add_apply,mul_add,integral_add (i B) (i C)]))
    (by intro t B; dsimp; simp [mul_left_comm _ t,integral_const_mul]))
    (∫ x in U, ‖V x‖) (by
      intro B
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le (iv.norm.mul_const ‖B‖)
      filter_upwards with x
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (B.norm_coe_le_norm x) (norm_nonneg _))

theorem inv_eval {B : Field} (h : IsUnit B) (x : E8) :
    Ring.inverse B x = (B x).inverse := by
  have m : B x * Ring.inverse B x = 1 := congrArg (fun f : Field => f x) (Ring.mul_inverse_cancel B h)
  have n : Ring.inverse B x * B x = 1 := congrArg (fun f : Field => f x) (Ring.inverse_mul_cancel B h)
  let v : Opˣ := ⟨B x,Ring.inverse B x,m,n⟩
  rw [ContinuousLinearMap.inverse_eq_ringInverse (ContinuousLinearEquiv.refl ℝ E8)]
  change Ring.inverse B x = Ring.inverse (v : Op)
  rw [Ring.inverse_unit]
  rfl

theorem term (B : Field) (J : Scalar) (x : E8) :
    pair g (scale J * (B * adj B)) x =
    ‖ContinuousLinearMap.adjoint (B x) (g x)‖^2 * J x := by
  change ⟪g x,J x • B x (ContinuousLinearMap.adjoint (B x) (g x))⟫ = _
  rw [real_inner_smul_right,← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq,mul_comm]


theorem analyt {D : Type} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B : D) : AnalyticAt ℝ (fun t : ℝ => Ring.inverse (1 + t • B)) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (1+t • B) := by
  let A := fun t : ℝ => (1:D) + t • B
  have ha : AnalyticAt ℝ A 0 := analyticAt_const.fun_add
    (analyticAt_id.fun_smul analyticAt_const)
  have hi : AnalyticAt ℝ Ring.inverse (A 0) := by
    simp [A]
    exact analyticAt_inverse (1 : Dˣ)
  exact ⟨hi.comp ha,ha.continuousAt.eventually
    (Units.isOpen.mem_nhds (show IsUnit (A 0) by simp [A]))⟩
end TRD
open TRD
set_option maxHeartbeats 1000000 in
theorem trDir {U : Set E8} {g : Vec} (mg : Measurable g) (ig : MemLp g 2 (vol U))
    (V : R8) (iv : Integrable V (vol U)) (B : E8 →ᵇ (E8 →L[ℝ] E8))
    {J : ℝ → E8 →ᵇ ℝ} (hj : AnalyticAt ℝ J 0) :
    AnalyticAt ℝ (fun t => ∫ x in U,
      (‖(ContinuousLinearMap.adjoint ((1 + t • B x : E8 →L[ℝ] E8).inverse)) (g x)‖^2 +
        V x)*J t x) 0 := by
  let A := fun t : ℝ => (1 : TRD.Field) + t • B
  obtain ⟨k,hu⟩ := analyt (D:=TRD.Field) B
  have p := (scale.analyticAt _ |>.comp hj).mul (k.mul ((adj.analyticAt _).comp k))
  apply (((kinetic mg ig).analyticAt _ |>.comp p).fun_add ((pot iv).analyticAt _ |>.comp hj)).congr
  filter_upwards [hu] with t ht
  let C := Ring.inverse (A t)
  change (∫ x in U, pair g (scale (J t) * (C * adj C)) x) + (∫ x in U, V x * J t x) = _
  have i : Integrable (fun x => V x * J t x) (vol U) :=
    iv.mul_bdd (J t).continuous.measurable.aestronglyMeasurable (ae_of_all _ (J t).norm_coe_le_norm)
  rw [← integral_add (pi_int mg ig _) i]
  apply integral_congr_ae
  filter_upwards with x
  rw [term,← add_mul]
  unfold C
  rw [inv_eval ht]
  rfl
#print axioms trDir




