import TRTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Real Set Filter Topology MeasureTheory Metric
open scoped NNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Window
open Cal

-- Ziemer 2.2.2 in both directions, in gradient notation.
axiom ziemer_2_2_2 {F : Vec} {U : Set E8}
    (op : IsOpen U) (bij : Function.Bijective F) (inv : F ⁻¹' U = U)
    {K L : ℝ≥0} (l : LipschitzWith K F) (a : AntilipschitzWith L F)
    {u : R8} {g : Vec} (f : H1 U u g) :
    ∃ d, H1 U (u ∘ Function.invFun F) d ∧
      ∀ᵐ x ∂vol U, g x = ContinuousLinearMap.adjoint (fderiv ℝ F x) (d (F x))

theorem trPullback {p : E8} {r : ℝ} {u : R8} {g X : Vec} (hr : 0 < r)
    (f : H1 (ball p r) u g) (h : testField (ball p r) X) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ d, H1 (ball p r) (moved u X t) d ∧
      SameTrace (ball p r) u (moved u X t) g d ∧
      (∀ᵐ x ∂vol (ball p r), d (x+t • X x) =
        ContinuousLinearMap.adjoint ((1+t • fderiv ℝ X x : E8 →L[ℝ] E8).inverse) (g x)) := by
  obtain ⟨K,l,ev⟩ := affineSmall h
  have c : Continuous (fun t : ℝ => ‖t‖ * (K:ℝ)) := by fun_prop
  filter_upwards [ev, c.continuousAt.eventually (gt_mem_nhds
    (show ‖(0:ℝ)‖ * (K:ℝ) < 1/2 by norm_num))] with t ht sm
  change ‖t‖ * (K:ℝ) < 1/2 at sm
  let F := fun x : E8 => x+t • X x
  have fixed (y : E8) (ny : y ∉ tsupport X) : F y = y := by
    simp [F,image_eq_zero_of_notMem_tsupport ny]
  have inv : F ⁻¹' ball p r = ball p r := by
    ext x
    change F x ∈ ball p r ↔ x ∈ ball p r
    constructor
    · intro a
      by_contra hn
      exact hn ((fixed x (mt (@h.2.2 x) hn)) ▸ a)
    · intro a
      by_contra hn
      have e : F x = x := ht.2.1 (fixed (F x) (mt (@h.2.2 (F x)) hn))
      exact hn (e.symm ▸ a)
  have lip : LipschitzWith (‖t‖₊ * K) (fun x => t • X x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (l.dist_le_mul x y) (norm_nonneg _)
  have ant : AntilipschitzWith 2 F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have b := lip.dist_le_mul x y
    simp only [NNReal.coe_mul,coe_nnnorm] at b
    have a := dist_triangle (F x) (F y) (y + t • X x)
    have e : dist (F x) (y + t • X x) = dist x y := dist_add_right _ _ _
    rw [e,show dist (F y) (y+t • X x) = dist (t • X x) (t • X y) by
      rw [dist_comm]; exact dist_add_left _ _ _] at a
    rw [NNReal.coe_ofNat]
    nlinarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨d,dd,eq⟩ := ziemer_2_2_2 isOpen_ball ht.2 inv (LipschitzWith.id.add lip) ant f
  refine ⟨d,dd,trTrace hr f dd h.2.1 h.2.2 ?_ ?_,?_⟩
  · intro y ny
    have e := Function.leftInverse_invFun ht.2.1 y
    change Function.invFun F (F y) = y at e
    rw [fixed y ny] at e
    exact congrArg u e
  · filter_upwards [eq] with x hx
    intro nx
    have e : F =ᶠ[𝓝 x] id := by
      filter_upwards [(isClosed_tsupport X).isOpen_compl.mem_nhds nx] with y hy
      exact fixed y hy
    change g x = ContinuousLinearMap.adjoint (fderiv ℝ F x) (d (F x)) at hx
    rw [e.fderiv_eq, fderiv_id, ContinuousLinearMap.adjoint_id, fixed x nx] at hx
    exact hx.symm
  filter_upwards [eq] with x hx
  let A := (1+t • fderiv ℝ X x : E8 →L[ℝ] E8)
  have der : HasFDerivAt F A x :=
    (hasFDerivAt_id x).add (((h.1.differentiable (by simp)) x).hasFDerivAt.const_smul t)
  have inj : Function.Injective A := by
    intro y z yz
    have b := (fderiv ℝ X x).le_opNorm (y-z)
    have n : ‖fderiv ℝ X x‖ ≤ (K:ℝ) := norm_fderiv_le_of_lipschitz ℝ l
    have e : t • fderiv ℝ X x (y-z) = -(y-z) := by
      have q := map_sub A y z
      rw [yz,sub_self] at q
      exact eq_neg_of_add_eq_zero_right q
    have j := congrArg norm e
    rw [norm_smul,norm_neg] at j
    by_contra ne
    have a := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    nlinarith [mul_le_mul_of_nonneg_left (b.trans
      (mul_le_mul_of_nonneg_right n a.le)) (norm_nonneg t)]
  let B := (LinearEquiv.ofInjectiveEndo A.toLinearMap inj).toContinuousLinearEquiv
  change g x = ContinuousLinearMap.adjoint (fderiv ℝ F x) (d (F x)) at hx
  rw [der.fderiv] at hx
  change d (F x) = ContinuousLinearMap.adjoint A.inverse (g x)
  rw [hx,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp]
  have iv : A.comp A.inverse = ContinuousLinearMap.id ℝ E8 := by
    change (B : E8 →L[ℝ] E8).comp (B : E8 →L[ℝ] E8).inverse = _
    rw [ContinuousLinearMap.inverse_equiv]
    ext y
    simp
  rw [iv,ContinuousLinearMap.adjoint_id]
  rfl
