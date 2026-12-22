import Main
import Vertex
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory
namespace Cone
open Frame

theorem power_tangent {u v m : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hm : 0 < m) (hm' : m ≤ 1) :
    v * Vertex.W (m-1) v - u * Vertex.W (m-1) u ≤
      m * Vertex.W (m-1) u * (v-u) := by
  have wt : ∀ t : ℝ, 0 ≤ t → t * Vertex.W (m-1) t = t^m := by
    intro t ht
    rcases ht.eq_or_lt with e | e
    · rw [← e,zero_mul,Real.zero_rpow hm.ne']
    rw [Vertex.W,if_pos e,mul_comm,← Real.rpow_add_one e.ne',sub_add_cancel]
  rw [wt v hv,wt u hu.le,Vertex.W,if_pos hu,Real.rpow_sub_one hu.ne']
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ v/u-1 by linarith [div_nonneg hv hu.le]) hm.le hm'
  rw [show 1+(v/u-1)=v/u by ring,Real.div_rpow hv hu.le] at h
  have a := (div_le_iff₀ (Real.rpow_pos_of_pos hu m)).mp h
  calc
    _ ≤ (1+m*(v/u-1))*u^m-u^m := by linarith
    _ = _ := by field_simp; ring

theorem full_local {F : Frame ℝ} {u v : Sample ℝ} {b m κ : ℝ}
    (hb : 0 < b) (hm : 0 < m) (hk : 0 < κ)
    (h : F.Conditions b m κ u v) :
    F.sq b v.t v.p v.G v.H v.T + b*κ*(v.t-u.t)^2 ≤
    energy v - energy u - (F.divZ b m⁻¹ v - F.divZ b m⁻¹ u) := by
  have hi := inv_mul_cancel₀ hm.ne'
  have g := F.gap b m m⁻¹ v.t v.p u.t u.p hb (inv_pos.mpr hm) hi
    (hk.trans_le h.lower) h.nonneg h.power h.phase
  have a := F.square b m m⁻¹ v.t v.p v.G v.H v.T h.unit hi
  have c := F.square b m m⁻¹ u.t u.p u.G u.H u.T h.unit hi
  have z : F.sq b u.t u.p u.G u.H u.T = 0 := by
    unfold Frame.sq
    rw [h.radial,h.angular,h.symm]
    ring
  have low := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.lower hb.le)
    (sq_nonneg (v.t-u.t))
  unfold energy divZ
  linarith

/-- Actual Bochner integrals. Only the energy and flux difference need
integrability. Both error terms inherit it from the pointwise estimate. -/
theorem real_gap {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F : X → Frame ℝ} {u v : X → Sample ℝ} {b m κ : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hm : 0 < m) (rel : b*m=2*b-1)
    (hk : 0 < κ) (hs : κ ≤ 6)
    (data : ∀ᵐ x ∂μ, Input (F x) b m κ (u x) (v x))
    (eu : Integrable (fun x => energy (u x)) μ)
    (ev : Integrable (fun x => energy (v x)) μ)
    (hf : Integrable (fun x => (F x).divZ b m⁻¹ (v x)-(F x).divZ b m⁻¹ (u x)) μ)
    (cancel : (∫ x, (F x).divZ b m⁻¹ (v x)-(F x).divZ b m⁻¹ (u x) ∂μ) = 0)
    (md : AEStronglyMeasurable (fun x => ((v x).t-(u x).t)^2) μ)
    (ms : AEStronglyMeasurable (fun x =>
      (F x).sq b (v x).t (v x).p (v x).G (v x).H (v x).T) μ) :
    (∫ x, (F x).sq b (v x).t (v x).p (v x).G (v x).H (v x).T ∂μ) +
      b*κ*(∫ x, ((v x).t-(u x).t)^2 ∂μ) ≤
        (∫ x, energy (v x) ∂μ) - ∫ x, energy (u x) ∂μ ∧
    ((∫ x, energy (v x) ∂μ) ≤ (∫ x, energy (u x) ∂μ) →
      ∀ᵐ x ∂μ, (v x).t = (u x).t) := by
  let S := fun x => (F x).sq b (v x).t (v x).p (v x).G (v x).H (v x).T
  let D := fun x => ((v x).t-(u x).t)^2
  let R := fun x => energy (v x)-energy (u x)-
    ((F x).divZ b m⁻¹ (v x)-(F x).divZ b m⁻¹ (u x))
  have ir : Integrable R μ := (ev.sub eu).sub hf
  have hS : 0 ≤ᵐ[μ] S := by
    filter_upwards [data] with x hx
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hx.transverse
  have hD : 0 ≤ᵐ[μ] D := ae_of_all μ fun x => sq_nonneg _
  have pos := mul_pos hb hk
  have cmp : ∀ᵐ x ∂μ, S x + b*κ*D x ≤ R x := by
    filter_upwards [data] with x hx
    exact full_local hb hm hk (assemble hb hb1 hm rel hk hs hx)
  have si : Integrable S μ := ir.mono' ms (by
    filter_upwards [cmp,hS,hD] with x h s d
    rw [Real.norm_eq_abs,abs_of_nonneg s]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg pos.le d)) h)
  have di : Integrable D μ := (ir.div_const (b*κ)).mono' md (by
    filter_upwards [cmp,hS,hD] with x h s d
    rw [Real.norm_eq_abs,abs_of_nonneg d]
    exact (le_div_iff₀ pos).mpr (by rw [mul_comm]; exact (le_add_of_nonneg_left s).trans h))
  have a := integral_mono_ae (si.add (di.const_mul (b*κ))) ir cmp
  simp only [Pi.add_apply,R] at a
  rw [integral_add si (di.const_mul _),integral_const_mul,integral_sub (show Integrable (fun x => energy (v x)-energy (u x)) μ from ev.sub eu) hf,
    integral_sub ev eu,cancel,sub_zero] at a
  refine ⟨a,fun h => ?_⟩
  have z : (∫ x, D x ∂μ) = 0 := by
    have sn := integral_nonneg_of_ae hS
    have dn := integral_nonneg_of_ae hD
    by_contra he
    linarith [mul_pos pos (lt_of_le_of_ne dn (Ne.symm he))]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hD di).mp z] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
end Cone
#print axioms Cone.power_tangent
#print axioms Cone.full_local
#print axioms Cone.real_gap
