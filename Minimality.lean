import Flux
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Cal
open Vertex
variable {U : Set E8} {m b κ : ℝ} {u v : R8} {g d N B : Vec} {a c : R8}

theorem nonzero (U : Set E8) : ∀ᵐ x ∂vol U, x ≠ 0 := by
  apply ae_restrict_of_ae
  simp [ae_iff]

theorem gap (hU : MeasurableSet U) (facts : SobolevFacts U)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 0 < b) (hk : 0 < κ)
    (hn : Growth N a 0) (hB : Growth B c 1)
    (cal : ∀ᵐ x ∂vol U, Calibrates b m (κ / ‖x‖^2) (a x) (c x) (u x) (N x) (B x) (g x))
    (hu : Finite U (2*(m-1)) u g) (hv : Finite U (2*(m-1)) v d)
    (tr : SameTrace U u v g d) :
    (∫ x in U, ‖d x-Y b m (v x) (N x) (B x)‖^2) +
      b*κ*(∫ x in U, ((v x-u x)/‖x‖)^2) ≤
      energy U (2*(m-1)) v d - energy U (2*(m-1)) u g := by
  let D := fun x => flux b m (a x) (c x) (v x) (N x) (B x) (d x) -
      flux b m (a x) (c x) (u x) (N x) (B x) (g x)
  let S := fun x => ‖d x-Y b m (v x) (N x) (B x)‖^2
  let T := fun x => ((v x-u x)/‖x‖)^2
  let F := fun x => ‖d x‖^2 + W (2*(m-1)) (v x)
  let G := fun x => ‖g x‖^2 + W (2*(m-1)) (u x)
  obtain ⟨hD,zD⟩ := flux_zero b hU facts hm hm' hn hB hu hv tr
  change Integrable D (vol U) at hD
  change (∫ x in U, D x) = 0 at zD
  have hi : Integrable F (vol U) := hv.grad_L2.norm.integrable_sq.add hv.pot
  have hj : Integrable G (vol U) := hu.grad_L2.norm.integrable_sq.add hu.pot
  have ht : Integrable T (vol U) := by
    have hh := ((facts.hardy _ _ hv.toH1).sub (facts.hardy _ _ hu.toH1)).integrable_sq
    simpa only [Pi.sub_apply,← sub_div,T] using hh
  have cmp : ∀ᵐ x ∂vol U, S x + b*κ*T x ≤ F x-G x-D x := by
    filter_upwards [cal,hv.pos,nonzero U] with x h y z
    have h1 := comparison hb hm hm' (div_pos hk (sq_pos_of_pos (norm_pos_iff.mpr z))) h y (d x)
    change S x + b*(κ / ‖x‖^2)*(v x-u x)^2 ≤ F x-G x-D x at h1
    rw [show b*κ*T x = b*(κ / ‖x‖^2)*(v x-u x)^2 by unfold T; rw [div_pow]; ring]
    exact h1
  have ms : Measurable S := by
    have my : Measurable (fun x => Y b m (v x) (N x) (B x)) :=
      ((pmeas m hv.val_meas).smul hn.mF).add ((measurable_const.mul hv.val_meas).smul hB.mF)
    exact (hv.grad_meas.sub my).norm.pow_const 2
  have hs : Integrable S (vol U) := by
    apply ((hi.sub hj).sub hD).mono' ms.aestronglyMeasurable
    filter_upwards [cmp] with x h
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ S x from sq_nonneg _)]
    exact (le_add_of_nonneg_right (mul_nonneg (mul_pos hb hk).le (sq_nonneg _))).trans h
  have l := integral_mono_ae (hs.add (ht.const_mul (b*κ))) ((hi.sub hj).sub hD) cmp
  simp only [Pi.add_apply,Pi.sub_apply] at l
  have k : Integrable (fun x => F x-G x) (vol U) := hi.sub hj
  rw [integral_add hs (ht.const_mul _),integral_const_mul,integral_sub k hD,integral_sub hi hj,
    zD,sub_zero] at l
  exact l

theorem minimality (hU : MeasurableSet U) (facts : SobolevFacts U)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 0 < b) (hk : 0 < κ)
    (hn : Growth N a 0) (hB : Growth B c 1)
    (cal : ∀ᵐ x ∂vol U, Calibrates b m (κ / ‖x‖^2) (a x) (c x) (u x) (N x) (B x) (g x))
    (hu : Finite U (2*(m-1)) u g) : Minimizes U (2*(m-1)) u g := by
  refine ⟨hu,?_⟩
  intro v d hv tr
  have h := gap hU facts hm hm' hb hk hn hB cal hu hv tr
  have sq0 : 0 ≤ ∫ x in U, ‖d x-Y b m (v x) (N x) (B x)‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  let T := fun x => ((v x-u x)/‖x‖)^2
  have ht : Integrable T (vol U) := by
    have hh := ((facts.hardy _ _ hv.toH1).sub (facts.hardy _ _ hu.toH1)).integrable_sq
    simpa only [Pi.sub_apply,← sub_div,T] using hh
  have tn : 0 ≤ᵐ[vol U] T := ae_of_all _ fun _ => sq_nonneg _
  have z := integral_nonneg_of_ae tn
  have pos := mul_pos hb hk
  have cmp : b*κ*(∫ x in U, T x) ≤
      energy U (2*(m-1)) v d - energy U (2*(m-1)) u g :=
    (le_add_of_nonneg_left sq0).trans h
  refine ⟨sub_nonneg.mp ((mul_nonneg pos.le z).trans cmp),fun hvu => ?_⟩
  have eq : (∫ x in U, T x) = 0 := by
    by_contra ne
    linarith [mul_pos pos (lt_of_le_of_ne z (Ne.symm ne))]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae tn ht).mp eq,nonzero U] with x hx hnz
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hx)).resolve_right
    (norm_ne_zero_iff.mpr hnz))
end Cone.Cal
#print axioms Cone.Cal.gap
#print axioms Cone.Cal.minimality
