import Chain
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Cal
variable {U : Set E8} {m : ℝ} {u v : R8} {g d : Vec}

def sqg (u : R8) (g : Vec) : Vec := fun x => (2*u x) • g x

theorem sqg_int (hu : H1 U u g) :
    Integrable (sqg u g) (vol U) := by
  apply ((hu.val_L2.integrable_mul hu.grad_L2.norm).const_mul (2:ℝ)).mono
    ((measurable_const.mul hu.val_meas).smul hu.grad_meas).aestronglyMeasurable
  filter_upwards with x
  simp [norm_smul,Real.norm_eq_abs,mul_assoc]

theorem sqg_weight (facts : SobolevFacts U) (hu : H1 U u g) :
    Integrable (fun x => ‖sqg u g x‖ / ‖x‖) (vol U) := by
  apply (((facts.hardy _ _ hu).integrable_mul hu.grad_L2.norm).const_mul (2:ℝ)).mono
    ((((measurable_const.mul hu.val_meas).smul hu.grad_meas).norm.div measurable_norm).aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_div,abs_abs,abs_of_nonneg (norm_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem flux_zero {N B : Vec} {a c : R8} (b : ℝ) (hU : MeasurableSet U)
    (facts : SobolevFacts U) (hm : 0 < m) (hm' : m ≤ 1)
    (hn : Growth N a 0) (hb : Growth B c 1)
    (hu : Finite U (2*(m-1)) u g) (hv : Finite U (2*(m-1)) v d)
    (tr : SameTrace U u v g d) :
    let D := fun x => flux b m (a x) (c x) (v x) (N x) (B x) (d x) -
      flux b m (a x) (c x) (u x) (N x) (B x) (g x)
    Integrable D (vol U) ∧ (∫ x in U, D x) = 0 := by
  intro D
  have wi {w : R8} {q : Vec} (h : Finite U (2*(m-1)) w q) :
      Integrable (fun x => primitive m w x / ‖x‖) (vol U) := by
    apply ((facts.hardy _ _ h.toH1).integrable_mul (pL2 h)).congr
    filter_upwards with x
    simp only [Pi.mul_apply,primitive,div_mul_eq_mul_div]
  have ti {w : R8} {q : Vec} (h : H1 U w q) :
      Integrable (fun x => (w x)^2 / ‖x‖^2) (vol U) := by
    simpa only [div_pow] using (facts.hardy _ _ h).integrable_sq
  let L := product N a (primitive m v-primitive m u) (derivative m v d-derivative m u g)
  let T := product B c ((fun x => v x^2)-(fun x => u x^2)) (sqg v d-sqg u g)
  obtain ⟨il,zl⟩ := facts.green N a 0 (by norm_num) hn _ _
    (power_trace hU facts hm hm' hu hv tr) ((pr_int hv).sub (pr_int hu))
    ((der_int hv).sub (der_int hu)) (by
      simpa only [Pi.sub_apply,Nat.zero_add,pow_one,sub_div] using (wi hv).sub (wi hu))
    (by simpa only [pow_zero,div_one] using ((der_int hv).sub (der_int hu)).norm)
  obtain ⟨it,zt⟩ := facts.green B c 1 le_rfl hb _ _
    (facts.squareTrace _ _ _ _ hu.toH1 hv.toH1 tr)
    (hv.val_L2.integrable_sq.sub hu.val_L2.integrable_sq)
    ((sqg_int hv.toH1).sub (sqg_int hu.toH1)) (by
      simpa only [Pi.sub_apply,show (1:ℕ)+1=2 by rfl,sub_div] using (ti hv.toH1).sub (ti hu.toH1))
    (by
      have h := (sqg_weight facts hv.toH1).add (sqg_weight facts hu.toH1)
      simp only [pow_one]
      apply h.mono' (by
        have mv : Measurable (sqg v d) := (measurable_const.mul hv.val_meas).smul hv.grad_meas
        have mu : Measurable (sqg u g) := (measurable_const.mul hu.val_meas).smul hu.grad_meas
        exact ((mv.sub mu).norm.div measurable_norm).aestronglyMeasurable)
      filter_upwards with x
      change ‖‖sqg v d x - sqg u g x‖ / ‖x‖‖ ≤ ‖sqg v d x‖ / ‖x‖ + ‖sqg u g x‖ / ‖x‖
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← add_div]
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
  change Integrable L (vol U) at il
  change Integrable T (vol U) at it
  have e : D = (fun x => 2*m⁻¹*L x) + (fun x => b*T x) := by
    funext x
    simp only [D,L,T,flux,linearFlux,quadFlux,product,primitive,derivative,P,sqg,Pi.add_apply,
      Pi.sub_apply,inner_sub_left,real_inner_smul_left]
    ring
  rw [e]
  refine ⟨(il.const_mul _).add (it.const_mul _),?_⟩
  change (∫ x in U, L x) = 0 at zl
  change (∫ x in U, T x) = 0 at zt
  simp only [Pi.add_apply]
  rw [integral_add (il.const_mul _) (it.const_mul _),integral_const_mul,integral_const_mul,
    zl,zt,mul_zero,mul_zero,add_zero]
end Cone.Cal
#print axioms Cone.Cal.flux_zero
