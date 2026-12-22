import WeakLines
open Real Set Filter Topology MeasureTheory Metric
open scoped ENNReal ContDiff
noncomputable section
namespace Cone.Literature
open Cal Window Coercive

theorem angle_test (L : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂angleMeasure) = ∫ h in (L-π/2)..L, weight L h * f (L-h) := by
  rw [angleMeasure,integral_withDensity_eq_integral_toReal_smul Angular.md
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change _ = ∫ h in (L-π/2)..L, (fun t => p t * f t) (L-h)
  rw [intervalIntegral.integral_comp_sub_left (fun t => p t * f t) L,sub_self,sub_sub_cancel,
    intervalIntegral.integral_of_le (by positivity),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp [Angular.density,ENNReal.toReal_ofReal (weight_deriv hx).1.le]

theorem integrate_test (L : ℝ) {g : R8} (mg : Measurable g) (ig : Integrable g)
    {R : ℝ} (pr : 0 < R) (zero : ∀ x, R ≤ ‖x‖ → g x = 0) :
    (∫ x, g x) = ∫ w, ∫ r in (0:ℝ)..R, ∫ h in (L-π/2)..L,
      r^7 * weight L h * g (coords (w,r,L-h)) ∂volume ∂volume ∂dirMeasure := by
  have i := coords_volume.integrable_comp_of_integrable ig
  rw [← coords_volume.map_eq,integral_map coords_volume.measurable.aemeasurable
    mg.aestronglyMeasurable]
  unfold coordMeasure at i ⊢
  simp only [Function.comp_def] at i
  rw [integral_prod _ i]
  apply integral_congr_ae
  filter_upwards [i.prod_right_ae] with w io
  rw [integral_prod _ io,radialMeasure,integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le pr.le,integral_Ioc_eq_integral_Ioo,
    ← Ioi_inter_Iio,← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  simp only [ENNReal.toReal_ofReal (pow_nonneg hr.le 7),smul_eq_mul]
  by_cases h : r < R
  · rw [indicator_of_mem (show r ∈ Iio R from h),angle_test L,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · rw [indicator_of_notMem (show r ∉ Iio R from h)]
    apply mul_eq_zero_of_right
    apply integral_eq_zero_of_ae
    filter_upwards [angle_ae] with t ht
    exact zero _ (by rw [coord_radius w hr ht]; exact le_of_not_gt h)

theorem polar_test {L : ℝ} (_hl : 0 < L) (_hu : L < π/2) (j : ℕ) (hj : j ≤ 1)
    (d e A : ℝ → ℝ) (cd : ContinuousOn d (angles L)) (ce : ContinuousOn e (angles L))
    (ia : IntegrableOn A (angles L)) (F : Vec) (a : R8) (mf : Measurable F) (ma : Measurable a)
    (data : ∀ x : E8, regular x →
      F x = (‖x‖^j)⁻¹ • combine x (d (distanceAngle L x)) (e (distanceAngle L x)) ∧
      a x = A (distanceAngle L x)/‖x‖^(j+1))
    (φ : R8) (cs : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (R : ℝ) (pr : 0 < R)
    (out : ∀ x, R ≤ ‖x‖ → φ x = 0 ∧ fderiv ℝ φ x = 0) :
    (∫ x, fderiv ℝ φ x (F x)) + (∫ x, φ x * a x) = ∫ w, ∫ r in (0:ℝ)..R, ∫ h in (L-π/2)..L,
      r^7 * weight L h * (fderiv ℝ φ (coords (w,r,L-h)) (F (coords (w,r,L-h))) +
      φ (coords (w,r,L-h)) * a (coords (w,r,L-h))) ∂volume ∂volume ∂dirMeasure := by
  have dc := cs.continuous_fderiv (by simp)
  have m : Measurable (fun x => fderiv ℝ φ x (F x)) :=
    (show Continuous (fun z : (E8 →L[ℝ] ℝ) × E8 => z.1 z.2) by fun_prop).measurable.comp
      (dc.measurable.prodMk mf)
  have bound {b : ℝ → ℝ} (i : IntegrableOn b (angles L)) :
      Integrable (fun t => b (L-t)) angleMeasure := by
    apply angle_integrable
    have z : IntervalIntegrable b volume L (L-π/2) := by
      apply IntervalIntegrable.symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])]
      exact i.mono_set Ioc_subset_Icc_self
    have t : IntervalIntegrable (fun t => b (L-t)) volume 0 (π/2) := by
      simpa using z.comp_sub_left L
    exact t.1.mono_set Ioo_subset_Ioc_self
  have loc (n : ℕ) (hn : n ≤ 2) {g : R8} (mg : Measurable g)
      {b : ℝ → ℝ} (i : IntegrableOn b (angles L))
      (eq : ∀ x, regular x → g x = b (distanceAngle L x) / ‖x‖^n) :
      IntegrableOn g (ball 0 R) := by
    apply separate_energy mg (α := -(n:ℝ)) (by norm_cast; omega) (bound i) _ pr
    intro w r t h k
    rw [eq _ (coord_regular w h k),distanceAngle,coord_angle w h k,coord_radius w h k,
      Real.rpow_neg h.le,Real.rpow_natCast,div_eq_mul_inv,mul_comm]
  have ia' := loc (j+1) (by omega) ma ia (fun x h => (data x h).2)
  have fi : IntegrableOn F (ball 0 R) := by
    have k := loc j (by omega) (g := fun x => (|d (distanceAngle L x)| + |e (distanceAngle L x)|)/‖x‖^j)
      ((measurable_range (cd.abs.add ce.abs)).div (measurable_norm.pow_const j)) ((cd.abs.add ce.abs).integrableOn_Icc) (fun _ _ => rfl)
    apply k.mono' mf.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae regular_ae] with x hx
    rw [(data x hx).1,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (by positivity),
      div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_add_le _ _).trans
    simp [norm_smul,hx.angular_unit,radial,hx.positive.ne']
  obtain ⟨C,hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous dc
  have i1 : Integrable (fun x => fderiv ℝ φ x (F x)) := by
    have io : IntegrableOn (fun x => fderiv ℝ φ x (F x)) (ball 0 R) := by
      apply (fi.norm.const_mul C).mono' m.aestronglyMeasurable
      exact ae_of_all _ fun x => ((fderiv ℝ φ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
    apply (io.integrable_indicator measurableSet_ball).congr
    filter_upwards with x
    by_cases h : ‖x‖ < R
    · simp [h]
    · simp [h,(out x (le_of_not_gt h)).2]
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuous cs.continuous
  have i2 : Integrable (fun x => φ x * a x) := by
    have io : IntegrableOn (fun x => φ x * a x) (ball 0 R) := ia'.bdd_mul cs.continuous.measurable.aestronglyMeasurable (ae_of_all _ hD)
    apply (io.integrable_indicator measurableSet_ball).congr
    filter_upwards with x
    by_cases h : ‖x‖ < R
    · simp [h]
    · simp [h,(out x (le_of_not_gt h)).1]
  rw [← integral_add i1 i2]
  apply integrate_test L (m.add (cs.continuous.measurable.mul ma)) (i1.add i2) pr
  intro x hx
  simp [(out x hx).1,(out x hx).2]

