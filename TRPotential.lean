import TRDir
import TREnergy
import TRJac
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff BoundedContinuousFunction
noncomputable section
namespace Cone.Window
open Cal Vertex

theorem trImage {U : Set E8} {X : Vec} (h : testField U X) {t : ℝ}
    (bij : Function.Bijective (fun y => y + t • X y)) :
    (fun y => y + t • X y) '' U = U := by
  have fix (x : E8) (hx : x ∉ U) : x + t • X x = x := by
    have a : X x = 0 := not_ne_iff.mp (fun hn => hx (h.2.2 (subset_tsupport X hn)))
    simp [a]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra bad
    have eq := bij.1 (fix _ bad)
    exact bad (eq.symm ▸ hx)
  · intro hy
    obtain ⟨x,eq⟩ := bij.2 y
    refine ⟨x,?_,eq⟩
    by_contra bad
    exact bad (((fix x bad).symm.trans eq).symm ▸ hy)

theorem trFormula {p : E8} {r γ : ℝ} {u : R8} {g X : Vec}
    (f : Cal.Finite (ball p r) γ u g) (h : testField (ball p r) X)
    {J : E8 →ᵇ ℝ} {t : ℝ} (bij : Function.Bijective (fun y => y + t • X y))
    (jac : ∀ x, J x = |(ContinuousLinearMap.id ℝ E8 + t • fderiv ℝ X x).det|)
    {d : Vec} (der : ∀ᵐ x ∂vol (ball p r), d (x+t • X x) =
      (ContinuousLinearMap.adjoint ((1+t • fderiv ℝ X x : E8 →L[ℝ] E8).inverse)) (g x)) :
    IntegrableOn (fun y => W γ (moved u X t y)) (ball p r) ∧
    (∫ x in ball p r, (‖(ContinuousLinearMap.adjoint
       ((1+t • fderiv ℝ X x : E8 →L[ℝ] E8).inverse)) (g x)‖^2 + W γ (u x))*J x) =
      energy (ball p r) γ (moved u X t) d := by
  have df : ∀ x ∈ ball p r, HasFDerivWithinAt (fun y => y + t • X y)
      (ContinuousLinearMap.id ℝ E8 + t • fderiv ℝ X x) (ball p r) x := by
    intro x _
    exact ((hasFDerivAt_id x).add (((h.1.differentiable (by simp)) x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have eq (x : E8) : moved u X t (x + t • X x) = u x :=
    congrArg u (Function.leftInverse_invFun bij.1 x)
  constructor
  · have q := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_ball df bij.1.injOn (fun y => W γ (moved u X t y))
    rw [trImage h bij] at q
    apply q.mpr
    simp only [← jac,eq,smul_eq_mul]
    exact f.pot.bdd_mul J.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ J.norm_coe_le_norm)
  · have q := integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_ball df bij.1.injOn (fun y => ‖d y‖^2 + W γ (moved u X t y))
    rw [trImage h bij] at q
    unfold energy
    rw [q]
    apply integral_congr_ae
    filter_upwards [der] with x hx
    rw [hx,eq,jac,smul_eq_mul,mul_comm]

theorem trEnergy {p : E8} {r γ : ℝ} (_hr : 0 < r) {u : R8} {g X : Vec}
    (f : Cal.Finite (ball p r) γ u g) (h : testField (ball p r) X)
    (pull : ∀ᶠ t in 𝓝 (0:ℝ), ∃ d, H1 (ball p r) (moved u X t) d ∧
      SameTrace (ball p r) u (moved u X t) g d ∧
      (∀ᵐ x ∂vol (ball p r), d (x+t • X x) =
        ContinuousLinearMap.adjoint ((1+t • fderiv ℝ X x : E8 →L[ℝ] E8).inverse) (g x)))
    (pos : ∀ x, 0 ≤ u x) :
    ∃ E : ℝ → ℝ, AnalyticAt ℝ E 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∃ d, Cal.Finite (ball p r) γ (moved u X t) d ∧
        E t = energy (ball p r) γ (moved u X t) d ∧ SameTrace (ball p r) u (moved u X t) g d) ∧
      E 0 = energy (ball p r) γ u g := by
  obtain ⟨J,aj,jac⟩ := trJac h
  obtain ⟨_,_,ev⟩ := affineSmall h
  have c := h.1.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (h.2.1.fderiv ℝ).exists_bound_of_continuous c
  let B := BoundedContinuousFunction.ofNormedAddCommGroup _ c M hM
  refine ⟨_,trDir f.grad_meas f.grad_L2 _ f.pot B aj,?_,?_⟩
  · filter_upwards [jac,ev,pull] with t j s a
    obtain ⟨d,k,z,e⟩ := a
    obtain ⟨pot,eq⟩ := trFormula f h s.2 j e
    exact ⟨d,⟨k,ae_of_all _ fun _ => pos _,pot⟩,eq,z⟩
  · have z := jac.self_of_nhds
    unfold energy
    apply integral_congr_ae
    filter_upwards with x
    change (‖(ContinuousLinearMap.adjoint
      ((1+(0:ℝ) • B x : E8 →L[ℝ] E8).inverse)) (g x)‖^2 + W γ (u x))*J 0 x = _
    rw [zero_smul,add_zero]
    simp [z x,ContinuousLinearMap.det,ContinuousLinearMap.one_def]
#print axioms trEnergy
