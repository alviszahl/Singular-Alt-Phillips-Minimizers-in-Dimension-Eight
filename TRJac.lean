import TransportDefs
import Mathlib.Topology.ContinuousMap.Bounded.Normed
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff BoundedContinuousFunction
noncomputable section
namespace Cone.Window
open Cal

theorem trJacBasis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E8) {U : Set E8} {X : Vec} (h : testField U X) :
    ∃ J : ℝ → (E8 →ᵇ ℝ), AnalyticAt ℝ J 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ x, J t x = |(ContinuousLinearMap.id ℝ E8 + t • fderiv ℝ X x).det| := by
  let coef (i k : ι) : (E8 →L[ℝ] E8) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.toMatrix b b A.toLinearMap i k
      map_add' := by intros; simp [LinearMap.toMatrix_apply]
      map_smul' := by intros; simp [LinearMap.toMatrix_apply] }
  have c := h.1.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (h.2.1.fderiv ℝ).exists_bound_of_continuous c
  let D (i k : ι) : E8 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => coef i k (fderiv ℝ X x)) ((coef i k).continuous_of_finiteDimensional.comp c)
    (‖(coef i k).toContinuousLinearMap‖*M) (fun x =>
      ((coef i k).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)))
  let B (t : ℝ) (i k : ι) := BoundedContinuousFunction.const E8
    (coef i k (ContinuousLinearMap.id ℝ E8)) + t • D i k
  let J (t : ℝ) := ∑ σ : Equiv.Perm (ι),
    BoundedContinuousFunction.const E8 (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ k, B t (σ k) k
  have a : AnalyticAt ℝ J 0 := by
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_prod
    intro k _
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have eq (t : ℝ) (x : E8) : J t x = (ContinuousLinearMap.id ℝ E8 + t • fderiv ℝ X x).det := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
    simp only [J,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.mul_apply,
      BoundedContinuousFunction.prod_apply,BoundedContinuousFunction.const_apply]
    apply Finset.sum_congr rfl
    intro σ _
    apply congrArg (fun y : ℝ => (↑↑(Equiv.Perm.sign σ) : ℝ)*y)
    apply Finset.prod_congr rfl
    intro k _
    change _ = coef (σ k) k (ContinuousLinearMap.id ℝ E8 + t • fderiv ℝ X x)
    rw [map_add,map_smul]
    rfl
  refine ⟨J,a,?_⟩
  filter_upwards [a.continuousAt.eventually (ball_mem_nhds _ one_pos)] with t ht x
  have e := (J t-J 0).norm_coe_le_norm x
  rw [dist_eq_norm] at ht
  have v := e.trans_lt ht
  have z : J 0 x = 1 := by rw [eq]; simp [ContinuousLinearMap.det]
  rw [BoundedContinuousFunction.sub_apply,z,Real.norm_eq_abs,abs_lt] at v
  rw [← eq,abs_of_pos (by linarith [v.1])]
theorem trJac {U : Set E8} {X : Vec} (h : testField U X) :
    ∃ J : ℝ → (E8 →ᵇ ℝ), AnalyticAt ℝ J 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ x, J t x = |(ContinuousLinearMap.id ℝ E8 + t • fderiv ℝ X x).det| :=
  trJacBasis (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis h
#print axioms trJac
