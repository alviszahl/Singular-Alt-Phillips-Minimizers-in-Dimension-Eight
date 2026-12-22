import AngularForce
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open MeasureTheory Filter Set Real Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular
open Cone.Coercive

theorem cut_tail {b L : ℝ} (hb : b ∈ Ioo 0 L) {f : ℝ → ℝ}
    (z : ∀ x, b ≤ x → f x = 0) :
    (∫ x in (0:ℝ)..L, f x) = ∫ x in (0:ℝ)..b, f x := by
  rw [intervalIntegral.integral_of_le (hb.1.trans hb.2).le,intervalIntegral.integral_of_le hb.1.le,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Iic b)
      (μ:=volume.restrict (Ioc 0 L)) (f:=f) (fun x h => z x (lt_of_not_ge h).le),
    Measure.restrict_restrict measurableSet_Iic]
  have e : Iic b ∩ Ioc 0 L = Ioc 0 b := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hb.2.le⟩⟩
  rw [e]

namespace RegularData
variable {L γ : ℝ} {u : Pair (arc L)} (d : RegularData γ u)
include d

theorem intWeighted : IntervalIntegrable (fun x => p x * u.2 x) volume 0 L := by
  letI := arc_finite L
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le d.hl.le]
  apply ((integrable_withDensity_iff md (fd L)).mp
    ((Lp.memLp u.2).integrable (by norm_num))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [density,ENNReal.toReal_ofReal (weight_pos d.hL hx).le,mul_comm]

theorem flux_test {b : ℝ} (hb : b ∈ Ioo 0 L) {g : ℝ → ℝ}
    (cg : Continuous g) (zg : ∀ x, b ≤ x → g x = 0) :
    (∫ x in (0:ℝ)..b, g x * (p x * u.2 x + flow γ u x)) = 0 := by
  let f := fun x => ∫ t in b..x, g t
  have df : ∀ x, HasDerivAt f (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable b x)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  have cf := continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)
  have zf : ∀ x, b ≤ x → f x = 0 := by
    intro x hx
    unfold f
    rw [← intervalIntegral.integral_zero (a:=b) (b:=x) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun t ht => zg t ht.1
  have e := d.euler_test hb cf cg df zf
  rw [cut_tail hb (f:=fun x => p x*g x*u.2 x) (by intro x hx; simp [zg x hx]),
      cut_tail hb (f:=fun x => f x * force γ u x) (by intro x hx; simp [zf x hx])] at e
  have i := (d.intForce hb).continuousOn_mul cf.continuousOn
  have j := ((d.contFlow hb).intervalIntegrable_of_Icc (μ:=volume) hb.1.le).continuousOn_mul cg.continuousOn
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le
    (cf.continuousOn.mul (d.contFlow hb))
    (fun x hx => (df x).mul (d.derivFlow ⟨hx.1,hx.2.trans hb.2⟩)) (j.add i)
  rw [intervalIntegral.integral_add j i,← e] at k
  simp only [zf b le_rfl,zero_mul,show flow γ u 0 = 0 by simp [flow],
    mul_zero,sub_zero] at k
  have m := (d.intWeighted.mono_set (c:=0) (d:=b) (by
    rw [uIcc_of_le hb.1.le,uIcc_of_le d.hl.le]
    exact Icc_subset_Icc_right hb.2.le)).continuousOn_mul cg.continuousOn
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add m j,add_comm]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using k

theorem flow_ae : ∀ᵐ x ∂volume, x ∈ Ioo 0 L → p x * u.2 x + flow γ u x = 0 := by
  have c : ContinuousOn (flow γ u) (Ioo 0 L) :=
    fun _ hx => (d.derivFlow hx).continuousAt.continuousWithinAt
  have i : IntegrableOn (fun x => p x * u.2 x) (Ioc 0 L) := d.intWeighted.1
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((i.locallyIntegrableOn.mono_set Ioo_subset_Ioc_self).add
      (c.locallyIntegrableOn measurableSet_Ioo))
  intro g cg hg sub
  by_cases ne : (tsupport g).Nonempty
  · obtain ⟨a,ha,ma⟩ := hg.exists_isMaxOn ne continuousOn_id
    obtain ⟨b,ab,bl⟩ := exists_between (sub ha).2
    have hb : b ∈ Ioo 0 L := ⟨(sub ha).1.trans ab,bl⟩
    have zg : ∀ x, b ≤ x → g x = 0 := by
      intro x hx
      by_contra hn
      exact (ab.trans_le hx).not_ge (ma (subset_tsupport g hn))
    have e := d.flux_test hb cg.continuous zg
    rw [intervalIntegral.integral_of_le hb.1.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro x hx
        have z : g x = 0 := by
          by_contra hn
          exact hx ⟨(sub (subset_tsupport g hn)).1,
            (show x ≤ a from ma (subset_tsupport g hn)).trans ab.le⟩
        simp [z])] at e
    exact e
  · have z : ∀ x, g x = 0 := fun x => by
      by_contra hn
      exact ne ⟨x,subset_tsupport g hn⟩
    simp [z]

#print axioms flow_ae

omit d in
def velocity (γ : ℝ) (u : Pair (arc L)) (x : ℝ) := -flow γ u x / p x

theorem contVelocity : ContinuousOn (velocity γ u) (Ioo 0 L) := by
  intro x hx
  exact ((d.derivFlow hx).continuousAt.neg.div
    (show Continuous p by unfold p; fun_prop).continuousAt
    (weight_pos d.hL (Ioo_subset_Ioc_self hx)).ne').continuousWithinAt

theorem velocity_ae : ⇑u.2 =ᵐ[volume.restrict (Ioc 0 L)] velocity γ u := by
  filter_upwards [ae_restrict_of_ae d.flow_ae,ae_restrict_mem measurableSet_Ioc,
    unweight d.hL (arc_lt L)] with x hx hm hl
  have hp := weight_pos d.hL hm
  unfold velocity
  rw [eq_div_iff hp.ne',mul_comm]
  exact eq_neg_of_add_eq_zero_left (hx ⟨hm.1,hl⟩)

theorem rep_formula {x : ℝ} (hx : x ∈ Ioc 0 L) :
    IntervalIntegrable (velocity γ u) volume x L ∧
    rep u x = -(∫ t in x..L, velocity γ u t) := by
  have eq := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hx.1.le)
    d.velocity_ae
  obtain ⟨a,ha⟩ := tail_test d.hL hx
  refine ⟨(ha u.2 _ EventuallyEq.rfl d.hc).1.congr_ae ?_,?_⟩
  · rw [uIoc_of_le hx.2]; exact eq
  · unfold rep
    rw [intervalIntegral.integral_of_le hx.2,intervalIntegral.integral_of_le hx.2,
      integral_congr_ae eq]

theorem derivRep {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (rep u) (velocity γ u x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_left
    (d.rep_formula (Ioo_subset_Ioc_self hx)).1
    (d.contVelocity.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (d.contVelocity.continuousAt (isOpen_Ioo.mem_nhds hx))).neg
  rw [neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using
    (d.rep_formula (Ioo_subset_Ioc_self hy)).2

#print axioms derivRep
