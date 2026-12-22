import CoordinateLaws
open Real Set Filter Topology MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace Cone.Window
open Cal Coercive

theorem radial_integral {R α : ℝ} (_pr : 0 < R) (ha : -8 < α) :
    Integrable ((Iio R).indicator (fun r : ℝ => r^α)) (radialMeasure 7) := by
  rw [integrable_indicator_iff measurableSet_Iio,IntegrableOn,radialMeasure,
    restrict_withDensity measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio]
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have i : IntervalIntegrable (fun r : ℝ => r^(α+7)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  apply (i.1.mono_set Ioo_subset_Ioc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [ENNReal.toReal_ofReal (pow_nonneg hx.1.le _),Real.rpow_add hx.1]
  norm_num

theorem weight_le (t : ℝ) : (Angular.density t).toReal ≤ 1 := by
  by_cases e : 0 ≤ p t
  · rw [Angular.density,ENNReal.toReal_ofReal e]
    unfold p
    nlinarith [sin_le_one (2*t),neg_one_le_sin (2*t),
      mul_nonneg (sub_nonneg.mpr (sin_le_one (2*t))) (sq_nonneg (sin (2*t)))]
  · simp [Angular.density,ENNReal.ofReal_of_nonpos (le_of_not_ge e)]

theorem angle_integrable {g : ℝ → ℝ} (i : IntegrableOn g (Ioo 0 (π/2))) :
    Integrable g angleMeasure := by
  rw [angleMeasure,integrable_withDensity_iff Angular.md (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply Integrable.mono i (i.aestronglyMeasurable.mul Angular.md.ennreal_toReal.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right (norm_nonneg _) (weight_le x)

instance : IsFiniteMeasure angleMeasure :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    (angle_integrable (integrableOn_const measure_Ioo_lt_top.ne))

theorem separate_energy {F : R8} (mf : Measurable F) {α : ℝ} (ha : -8 < α)
    {g : ℝ → ℝ} (ig : Integrable g angleMeasure)
    (e : ∀ (d : Directions) (r t : ℝ), 0 < r → t ∈ Ioo 0 (π/2) →
      F (coords (d,r,t)) = r^α * g t) {R : ℝ} (_pr : 0 < R) :
    IntegrableOn F (ball 0 R) := by
  rw [← integrable_indicator_iff measurableSet_ball,← coords_volume.map_eq,
    integrable_map_measure (mf.indicator measurableSet_ball).aestronglyMeasurable
      coords_volume.measurable.aemeasurable]
  apply (((radial_integral _pr ha).mul_prod ig).comp_snd dirMeasure).congr
  filter_upwards [coords_ae] with z hz
  rcases z with ⟨d,r,t⟩
  obtain ⟨p,h⟩ := hz
  simp only [Function.comp_apply,indicator,mem_ball,dist_zero_right,coord_radius d p h,
    mem_Iio,e d r t p h]
  split <;> simp only [zero_mul]

theorem inward_integrable {L : ℝ} (hl : 0 < L) {g : ℝ → ℝ}
    (i : IntegrableOn g (Ioc 0 L)) :
    Integrable (fun t => if 0 < L-t then g (L-t) else 0) angleMeasure := by
  have a : IntervalIntegrable g volume L 0 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mpr i).symm
  have b : IntervalIntegrable (fun t => g (L-t)) volume 0 L := by
    simpa using a.comp_sub_left L
  apply angle_integrable
  have h : IntegrableOn (fun t => g (L-t)) (Ioo 0 L) := b.1.mono_set Ioo_subset_Ioc_self
  have j := (integrable_indicator_iff measurableSet_Ioo).mpr h
  apply j.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp [indicator,ht.1,sub_pos]

#print axioms separate_energy
