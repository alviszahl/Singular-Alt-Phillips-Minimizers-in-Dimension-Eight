import FieldTrace
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Rational

def angles (L : ℝ) := Icc (L-π/2) L

theorem normalizer_cont (L : ℝ) : Continuous (normalizer L) := by
  unfold normalizer R X; fun_prop

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem ext_denom {h : ℝ} (hh : h ∈ angles L) (e : h ≤ 0) :
    1 ≤ 1-amp γ L*Y L h := by
  have y : Y L h ≤ 0 := sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [a.angle.1,pi_pos]) (by linarith [hh.1]) (by linarith))
  linarith [mul_nonpos_of_nonneg_of_nonpos a.calibration_params.nonneg y]

theorem z_pos {h : ℝ} (hh : h ∈ Ioc 0 L) : 0 < Z (beta γ) γ (f L) h :=
  mul_pos (exponents a.small).1 (Real.rpow_pos_of_pos (a.family.pos L a.angle h hh) _)

theorem values_cont : ContinuousOn (f L) (Icc 0 L) ∧ ContinuousOn (v L) (Ioc 0 L) := by
  have c := a.patch.sol.1
  have t : MapsTo (fun x => L-x) (Icc 0 L) (Icc 0 L) :=
    fun _ hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have u : MapsTo (fun x => L-x) (Ioc 0 L) (Ico 0 L) :=
    fun _ hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
  constructor
  · simpa [Function.comp_def] using c.cont.comp (continuousOn_const.sub continuousOn_id) t
  · simpa [Function.comp_def] using (c.slope.comp (continuousOn_const.sub continuousOn_id) u).neg

theorem fields_cont :
    ContinuousOn (radialD γ L (f L)) (angles L) ∧
    ContinuousOn (angularD γ L (f L) (v L)) (angles L) := by
  have cz : ContinuousOn (Z (beta γ) γ (f L)) (Ioc 0 L) :=
    continuousOn_const.mul ((a.values_cont.1.mono Ioc_subset_Icc_self).rpow_const
      fun h hh => .inl (a.family.pos L a.angle h hh).ne')
  have cv : ContinuousOn (V γ (f L) (v L)) (Ioc 0 L) :=
    a.values_cont.2.mul ((a.values_cont.1.mono Ioc_subset_Icc_self).rpow_const
      fun h hh => .inl (a.family.pos L a.angle h hh).ne')
  have cy : Continuous (Y L) := by unfold Y X; fun_prop
  have cs : Continuous (S L) := by unfold S; fun_prop
  have cn := normalizer_cont L
  have cr : Continuous (radialN L) :=
    (continuous_const.mul cy).div cn fun h => (a.n_pos h).ne'
  have ca : Continuous (angularN L) := cs.div cn fun h => (a.n_pos h).ne'
  have both : ∀ h ∈ angles L, ContinuousWithinAt (radialD γ L (f L)) (angles L) h ∧
      ContinuousWithinAt (angularD γ L (f L) (v L)) (angles L) h := by
    intro h hh
    rcases lt_trichotomy h 0 with e|e|e
    · have nz : 1-amp γ L*Y L h ≠ 0 := by linarith [a.ext_denom hh e.le]
      have c : ContinuousAt (fun t => -S L t*(amp γ L/(1-amp γ L*Y L t))) h :=
        cs.continuousAt.neg.mul (continuousAt_const.div
          (continuousAt_const.sub (continuousAt_const.mul cy.continuousAt)) nz)
      constructor
      · apply ContinuousAt.continuousWithinAt
        apply (show ContinuousAt (fun _ : ℝ => (-5/2:ℝ)) h from continuousAt_const).congr
        filter_upwards [gt_mem_nhds e] with t ht
        simp [radialD,not_lt.mpr (le_of_lt ht)]
      · apply ContinuousAt.continuousWithinAt
        apply c.congr
        filter_upwards [gt_mem_nhds e] with t ht
        simp [angularD,not_lt.mpr (le_of_lt ht)]
    · subst h
      exact ⟨a.radial_trace.continuousWithinAt,a.angular_trace.continuousWithinAt⟩
    have m : h ∈ Ioc 0 L := ⟨e,hh.2⟩
    have sub : Ioc 0 L ∈ 𝓝[angles L] h := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e)]
        with x hx he using ⟨he,hx.2⟩
    constructor
    · apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ sub
      apply ((show ContinuousWithinAt (fun _ : ℝ => (1:ℝ)) (Ioc 0 L) h from continuousWithinAt_const).sub (cr.continuousWithinAt.div (cz h m) (a.z_pos m).ne')).congr
      · intro x hx; simp [radialD,hx.1]
      · simp [radialD,e]
    · apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ sub
      apply (((cv h m).sub ca.continuousWithinAt).div (cz h m) (a.z_pos m).ne').congr
      · intro x hx; simp [angularD,hx.1]
      · simp [angularD,e]
  exact ⟨fun h hh => (both h hh).1,fun h hh => (both h hh).2⟩

theorem fields_bounded : ∃ C : ℝ, 0 < C ∧ ∀ h ∈ angles L,
    |radialD γ L (f L) h| + |angularD γ L (f L) (v L) h| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (a.fields_cont.1.abs.add a.fields_cont.2.abs)
  refine ⟨max C 1,by positivity,fun h hh => le_max_of_le_left ?_⟩
  exact (le_abs_self _).trans (hC h hh)

#print axioms fields_bounded
