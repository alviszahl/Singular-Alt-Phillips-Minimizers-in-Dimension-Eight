import Lift
open Real Set Filter Topology
noncomputable section
namespace Cone.Cal

theorem lift_continuous (T : Split) {L b : ℝ} (hl : 0<L) (hr : L<π/2) (hb : 0<b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) (hz : f L=0) :
    Continuous (lift T L b f) := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two hl hr
  have ca : Continuous (fun x => ‖(T x).1‖) := by fun_prop
  have cb : Continuous (fun x => ‖(T x).2‖) := by fun_prop
  have cp : Continuous (fun x : E8 => ‖x‖^b) :=
    (Real.continuous_rpow_const hb.le).comp continuous_norm
  have an : ∀ x, 0 ≤ angle T x :=
    fun x => arctan_nonneg.mpr (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have inside : ∀ x ∈ phase T L, angle T x < L := by
    intro x hx
    change ‖(T x).2‖ < tan L * ‖(T x).1‖ at hx
    have pos : 0 < ‖(T x).1‖ := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hn,norm_nonneg (T x).2]
    have e := arctan_strictMono ((div_lt_iff₀ pos).mpr hx)
    rwa [arctan_tan (by linarith [pi_pos] : -(π/2)<L) hr] at e
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x=0
  · subst x
    obtain ⟨M,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have l : Tendsto (fun x : E8 => ‖x‖^b * |M|) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hb.ne'] using (cp.tendsto 0).mul_const |M|
    have z : lift T L b f 0=0 := by simp [lift,phase]
    unfold ContinuousAt
    rw [z]
    apply squeeze_zero_norm (a:=fun x : E8 => ‖x‖^b * |M|) _ l
    intro y
    unfold lift
    split
    next hy =>
      rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left ((bd _ ⟨an y,(inside y hy).le⟩).trans (le_abs_self M))
        (Real.rpow_nonneg (norm_nonneg _) _)
    next => rw [norm_zero]; positivity
  by_cases hx : (T x).1=0
  · have hn : (T x).2 ≠ 0 := by
      intro he
      exact h (T.injective (by rw [map_zero]; exact Prod.ext hx he))
    have nb : ∀ᶠ y in 𝓝 x, tan L * ‖(T y).1‖ < ‖(T y).2‖ :=
      (isOpen_lt (continuous_const.mul ca) cb).mem_nhds
        (show tan L * ‖(T x).1‖ < ‖(T x).2‖ by simpa [hx] using norm_pos_iff.mpr hn)
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [nb] with y hy
    exact (if_neg (show y ∉ phase T L from not_lt.mpr hy.le)).symm
  have ac : ContinuousAt (angle T) x :=
    Real.continuous_arctan.continuousAt.comp
      (cb.continuousAt.div ca.continuousAt (norm_ne_zero_iff.mpr hx))
  have cut := ac.min (continuousAt_const (y:=L))
  have mem : ∀ y, min (angle T y) L ∈ Icc 0 L :=
    fun y => ⟨le_min (an y) hl.le,min_le_right _ _⟩
  have comp : ContinuousAt (fun y => f (min (angle T y) L)) x :=
    (hf _ (mem x)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cut,Eventually.of_forall mem⟩)
  apply (cp.continuousAt.mul comp).congr
  have nb : ∀ᶠ y in 𝓝 x, 0 < ‖(T y).1‖ :=
    ca.continuousAt.eventually (lt_mem_nhds (norm_pos_iff.mpr hx))
  filter_upwards [nb] with y hy

  by_cases yp : y ∈ phase T L
  · simp [lift,yp,min_eq_left (inside y yp).le]
  have e : tan L ≤ ‖(T y).2‖/‖(T y).1‖ := (le_div_iff₀ hy).mpr (le_of_not_gt yp)
  have u := arctan_strictMono.monotone e
  rw [arctan_tan (by linarith [pi_pos] : -(π/2)<L) hr] at u
  simp [lift,yp,min_eq_right (show L ≤ angle T y from u),hz]
end Cone.Cal
#print axioms Cone.Cal.lift_continuous
