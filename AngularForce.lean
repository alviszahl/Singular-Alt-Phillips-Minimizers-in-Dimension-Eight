import FirstVariation
import Neighborhood
open MeasureTheory Filter Set Real Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular
open Cone.Coercive Cone.Window

structure RegularData {L : ℝ} (γ : ℝ) (u : Pair (arc L)) : Prop where
  hl : 0 < L
  hL : L < π/2
  hc : -1/20 ≤ cos (2*L)
  hg : γ < 0
  weak : WeakProfile γ L u
  eq : ⇑u.1 =ᵐ[arc L] rep u
  dec : AntitoneOn (rep u) (Ioc 0 L)
  pos : ∀ x ∈ Ioo 0 L, 0 < rep u x

variable {L γ : ℝ} {u : Pair (arc L)}

theorem regular_data (hl : 0 < L) (hL : L < π/2) (hc : -1/20 ≤ cos (2*L))
    (hg : γ < 0) (hw : WeakProfile γ L u) : RegularData γ u := by
  have eq := rep_eq hL hc hw.1
  have n : 0 ≤ lam γ := by
    have : 0 < 2-γ := by linarith
    unfold lam beta
    positivity
  have dec := rep_decreasing hL hc (derivative_sign n hw.2.2.1 hw.2.2.2.2.2.1)
  exact ⟨hl,hL,hc,hg,hw,eq,dec,rep_positive hL eq hw.2.2.1 dec⟩

def force (γ : ℝ) (u : Pair (arc L)) (x : ℝ) :=
  p x * (lam γ * rep u x - γ/2 * rep u x ^ (γ-1))

def flow (γ : ℝ) (u : Pair (arc L)) (x : ℝ) := ∫ t in (0:ℝ)..x, force γ u t

namespace RegularData
variable (d : RegularData γ u)
include d

theorem contForce : ContinuousOn (force γ u) (Ioo 0 L) := by
  have c := (rep_cont d.hL d.hc u).mono Ioo_subset_Ioc_self
  exact (show Continuous p by unfold p; fun_prop).continuousOn.mul
    ((continuousOn_const.mul c).sub (continuousOn_const.mul
      (c.rpow_const (fun x hx => .inl (d.pos x hx).ne'))))

theorem intForce {b : ℝ} (hb : b ∈ Ioo 0 L) :
    IntervalIntegrable (force γ u) volume 0 b := by
  letI := arc_finite L
  have i : Integrable (rep u) (arc L) :=
    ((Lp.memLp u.1).integrable (by norm_num)).congr d.eq
  have j : Integrable (fun x => p x * rep u x) (volume.restrict (Ioc 0 L)) := by
    apply ((integrable_withDensity_iff md (fd L)).mp i).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [density,ENNReal.toReal_ofReal (weight_pos d.hL hx).le,mul_comm]
  have k : IntegrableOn (fun x => p x * rep u x ^ (γ-1)) (Ioc 0 b) := by
    have s : Ioc (0:ℝ) b ⊆ Ioo 0 L := fun x hx => ⟨hx.1,hx.2.trans_lt hb.2⟩
    have c := (rep_cont d.hL d.hc u).mono (s.trans Ioo_subset_Ioc_self)
    have pc : Continuous p := by unfold p; fun_prop
    apply (((pc.mul (continuous_const (y:=rep u b ^ (γ-1)))).integrableOn_Icc
      (a:=(0:ℝ)) (b:=b) (μ:=volume)).mono_set
        Ioc_subset_Icc_self).mono'
    · exact (pc.continuousOn.mul (c.rpow_const
        (fun x hx => .inl (d.pos x (s hx)).ne'))).aestronglyMeasurable measurableSet_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hp := weight_pos d.hL (Ioo_subset_Ioc_self (s hx))
    rw [Real.norm_of_nonneg (mul_nonneg hp.le (Real.rpow_nonneg (d.pos x (s hx)).le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (d.pos b hb)
      (d.dec (Ioo_subset_Ioc_self (s hx)) (Ioo_subset_Ioc_self hb) hx.2)
      (by linarith [d.hg])) hp.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
  apply ((((show IntegrableOn _ _ _ from j).mono_set (Ioc_subset_Ioc_right hb.2.le)).const_mul
    (lam γ)).sub (k.const_mul (γ/2))).congr
  exact ae_of_all _ fun x => by simp [force]; ring

theorem contFlow {b : ℝ} (hb : b ∈ Ioo 0 L) :
    ContinuousOn (flow γ u) (Icc 0 b) := by
  have i : IntegrableOn (force γ u) (uIcc 0 b) := by
    rw [uIcc_of_le hb.1.le,integrableOn_Icc_iff_integrableOn_Ioc]
    exact (d.intForce hb).1
  simpa [uIcc_of_le hb.1.le,flow] using intervalIntegral.continuousOn_primitive_interval i

theorem derivFlow {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (flow γ u) (force γ u x) x :=
  intervalIntegral.integral_hasDerivAt_right (d.intForce hx)
    (d.contForce.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (d.contForce.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem euler_test {b : ℝ} (hb : b ∈ Ioo 0 L) {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (df : ∀ x, HasDerivAt f (g x) x)
    (zf : ∀ x, b ≤ x → f x = 0) :
    (∫ x in (0:ℝ)..L, p x*g x*u.2 x) = ∫ x in (0:ℝ)..L, f x * force γ u x := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (cf.continuousOn (s:=Icc 0 L))
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (cg.continuousOn (s:=Icc 0 L))
  have mf := bounded_lp (L:=L) (C:=C) cf.measurable fun x hx => hC x (Ioc_subset_Icc_self hx)
  have mg := bounded_lp (L:=L) (C:=D) cg.measurable fun x hx => hD x (Ioc_subset_Icc_self hx)
  let v := (mf.toLp f,mg.toLp g)
  have gv : v ∈ space L := (core L).le_topologicalClosure
    ⟨f,g,cf.continuousOn,zf L hb.2.le,fun t _ => df t,mf.coeFn_toLp,mg.coeFn_toLp⟩
  have opt : ∀ y ∈ space L, cost γ y.1 ≠ ⊤ → J (lam γ) γ u ≤ J (lam γ) γ y :=
    fun y gy fy => (le_add_of_nonneg_right (by positivity)).trans (d.weak.2.2.2.1 y gy fy)
  have e := weak_euler d.hg (d.pos b hb) (show 0 < max C 1 by positivity)
    d.weak.1 d.weak.2.1 opt gv (by
      filter_upwards [arc_mem L,mf.coeFn_toLp,d.eq] with x hx he hu
      change |mf.toLp f x| ≤ _ ∧ (mf.toLp f x ≠ 0 → _)
      rw [he,hu,← Real.norm_eq_abs]
      refine ⟨le_max_of_le_left (hC x (Ioc_subset_Icc_self hx)),fun hn =>
        d.dec hx (Ioo_subset_Ioc_self hb) (le_of_not_ge fun h => hn (zf x h))⟩)
  rw [← (pairing d.hl d.hL d.hc u.2 v.2 EventuallyEq.rfl mg.coeFn_toLp).2,e]
  unfold arc
  rw [integral_withDensity_eq_integral_toReal_smul md (fd L),
    intervalIntegral.integral_of_le d.hl.le]
  apply integral_congr_ae
  filter_upwards [unweight d.hL mf.coeFn_toLp,unweight d.hL d.eq,ae_restrict_mem measurableSet_Ioc]
    with x he hu hx
  simp only [v,smul_eq_mul,he,hu,density,ENNReal.toReal_ofReal (weight_pos d.hL hx).le,force]
  ring
