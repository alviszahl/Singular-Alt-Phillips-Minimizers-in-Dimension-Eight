import IdentifyFlow
open MeasureTheory Filter Set Real Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular
open Cone.Coercive Cone.Window RegularData

theorem cubic {x : ℝ} (hx : 0 < x) (h : x ≤ π/4) :
    x^3 / 8 ≤ p x ∧ p x ≤ x^3 := by
  have e := Real.mul_le_sin (show 0 ≤ 2*x by positivity) (by linarith)
  have t : x ≤ 2/π*(2*x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four hx.le]
  have b := t.trans e
  have a := pow_le_pow_left₀ hx.le b 3
  have c := pow_le_pow_left₀ (hx.le.trans b) (Real.sin_le (by linarith)) 3
  unfold p
  constructor <;> linarith

namespace RegularData
variable {L γ : ℝ} {u : Pair (arc L)} (d : RegularData γ u)
include d

theorem crudeBound {b : ℝ} (hb : b ∈ Ioo 0 L) (small : b ≤ π/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioc 0 b, x * rep u x ≤ C := by
  let E := fun t => p t * u.2 t ^ 2
  obtain ⟨ie,ee⟩ := norm_formula d.hl d.hL d.hc u.2 EventuallyEq.rfl
  have i : IntervalIntegrable E volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le d.hl.le).mpr (ie.mono_set Ioc_subset_Icc_self)
  have pb := d.pos b hb
  refine ⟨b*rep u b + ‖u.2‖^2 + 4,by have := hb.1; positivity,?_⟩
  intro x hx
  have px := hx.1
  have xl := hx.2.trans hb.2.le
  have ie' : IntervalIntegrable E volume x b := i.mono_set (by
    rw [uIcc_of_le hx.2,uIcc_of_le d.hl.le]
    exact Icc_subset_Icc px.le hb.2.le)
  have ub : (∫ t in x..b, E t) ≤ ‖u.2‖^2 := by
    rw [ee]
    apply intervalIntegral.integral_mono_interval px.le hx.2 hb.2.le _ i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (weight_pos d.hL ht).le (sq_nonneg _)
  let H := fun t : ℝ => 8*x^2/t^3
  have nz : ∀ t ∈ Icc x b, 0 < t := fun _ ht => px.trans_le ht.1
  have ch : ContinuousOn H (Icc x b) := by
    unfold H
    exact continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero _ (nz t ht).ne'
  have ih := ch.intervalIntegrable_of_Icc (μ:=volume) hx.2
  have uh : (∫ t in x..b, H t) ≤ 4 := by
    have c : ContinuousOn (fun t => -4*x^2/t^2) (Icc x b) :=
      continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero _ (nz t ht).ne'
    have a := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 c (fun t ht => by
      have pt := px.trans ht.1
      convert ((hasDerivAt_const t (-4*x^2)).div ((hasDerivAt_id' t).pow 2) (by simp; positivity)) using 1
      norm_num [H]
      field_simp
      ring) ih
    rw [a,show -4*x^2/x^2 = -4 by field_simp]
    have := hb.1
    have a' : -4*x^2/b^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
    linarith
  have it (t : ℝ) (ht : t ∈ Ioc 0 L) : IntervalIntegrable (⇑u.2) volume t L := by
    obtain ⟨a,ha⟩ := tail_test d.hL ht
    exact (ha _ _ EventuallyEq.rfl d.hc).1
  have ib := it b (Ioo_subset_Ioc_self hb)
  have ix := (it x ⟨px,xl⟩).trans ib.symm
  have cmp := intervalIntegral.integral_mono_on hx.2 (ix.const_mul (-x)) (ie'.add ih) (by
    intro t ht
    have pt := nz t ht
    have low := (cubic pt (ht.2.trans small)).1
    change -x * u.2 t ≤ p t * u.2 t ^ 2 + 8*x^2/t^3
    have a := mul_le_mul_of_nonneg_right low (sq_nonneg (u.2 t))
    apply le_trans _ (add_le_add_left a _)
    field_simp
    nlinarith [sq_nonneg (t^3*u.2 t + 4*x)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ie' ih] at cmp
  have e : rep u x = rep u b - (∫ t in x..b, u.2 t) := by
    unfold rep
    rw [← intervalIntegral.integral_add_adjacent_intervals ix ib]
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hx.2 pb.le]

theorem forceBound {b : ℝ} (hb : b ∈ Ioo 0 L) (small : b ≤ π/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioc 0 b, |force γ u x| ≤ C*x^2 := by
  obtain ⟨A,pa,ha⟩ := d.crudeBound hb small
  have pb := d.pos b hb
  have h := hb.1
  have ng := d.hg
  have ng' := neg_pos.mpr ng
  have pl : 0 < lam γ := by
    have : 0 < 2-γ := by linarith
    unfold lam beta
    positivity
  refine ⟨lam γ*A + (-γ/2)*rep u b^(γ-1)*b,by positivity,?_⟩
  intro x hx
  have px := hx.1
  have xl : x ∈ Ioo 0 L := ⟨px,hx.2.trans_lt hb.2⟩
  have pf := d.pos x xl
  have pp := weight_pos d.hL (Ioo_subset_Ioc_self xl)
  have t := Real.rpow_le_rpow_of_nonpos pb
    (d.dec (Ioo_subset_Ioc_self xl) (Ioo_subset_Ioc_self hb) hx.2) (show γ-1 ≤ 0 by linarith)
  have k := (cubic px (hx.2.trans small)).2
  unfold force
  rw [sub_eq_add_neg,← neg_mul,← neg_div,abs_of_pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right k (by positivity))
  have q := mul_le_mul t hx.2 px.le (Real.rpow_nonneg pb.le _)
  linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (-γ/2)*x^2 by positivity),
    mul_le_mul_of_nonneg_left (ha x hx) (show 0 ≤ lam γ*x^2 by positivity)]

theorem velocityBound {b : ℝ} (hb : b ∈ Ioo 0 L) (small : b ≤ π/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioc 0 b, |velocity γ u x| ≤ C := by
  obtain ⟨A,pa,ha⟩ := d.forceBound hb small
  refine ⟨8*A,by positivity,?_⟩
  intro x hx
  have px := hx.1
  have xl : x ∈ Ioo 0 L := ⟨px,hx.2.trans_lt hb.2⟩
  have pp := weight_pos d.hL (Ioo_subset_Ioc_self xl)
  rw [velocity,abs_div,abs_neg,abs_of_pos pp,div_le_iff₀ pp]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs px.le)
  apply le_trans (intervalIntegral.integral_mono_on_of_le_Ioo px.le (d.intForce xl).abs
    (intervalIntegrable_const (c:=A*x^2)) (fun t ht =>
      (ha t ⟨ht.1,ht.2.le.trans hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) pa.le)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (cubic px (hx.2.trans small)).1 pa.le]

#print axioms velocityBound
