import BlockVolume
open Real Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace Cone.Window

theorem density_transfer {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν)
    {w : B → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving f (μ.withDensity (fun a => w (f a))) (ν.withDensity w) := by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator (h.measurable hs),← lintegral_indicator hs]
  exact h.lintegral_comp (hw.indicator hs)

theorem plane_volume :
    MeasurePreserving polarCoord.symm ((volume.restrict polarCoord.target).withDensity
      (fun p => ENNReal.ofReal p.1)) volume := by
  refine ⟨continuous_polarCoord_symm.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply continuous_polarCoord_symm.measurable hs,
    withDensity_apply _ (continuous_polarCoord_symm.measurable hs),
    ← lintegral_indicator (continuous_polarCoord_symm.measurable hs)]
  have e := lintegral_comp_polarCoord_symm (s.indicator (fun _ => (1:ℝ≥0∞)))
  rw [lintegral_indicator hs,setLIntegral_one] at e
  refine Eq.trans ?_ e
  apply lintegral_congr
  intro x
  by_cases h : polarCoord.symm x ∈ s
  · rw [indicator_of_mem (show x ∈ polarCoord.symm ⁻¹' s from h),indicator_of_mem h,
      smul_eq_mul,mul_one]
  · rw [indicator_of_notMem (show x ∉ polarCoord.symm ⁻¹' s from h),indicator_of_notMem h,
      smul_zero]


def quadrant := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
def sector := Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) (π/2)

theorem sector_eq : polarCoord.symm ⁻¹' quadrant ∩ polarCoord.target = sector := by
  ext ⟨r,t⟩
  change ((0 < r*cos t ∧ 0 < r*sin t) ∧ 0 < r ∧ -π < t ∧ t < π) ↔
    (0 < r ∧ 0 < t ∧ t < π/2)
  constructor
  · rintro ⟨⟨c,s⟩,p,lo,hi⟩
    refine ⟨p,?_,?_⟩
    · by_contra! n
      exact s.not_ge (mul_nonpos_of_nonneg_of_nonpos p.le
        (sin_nonpos_of_nonpos_of_neg_pi_le n lo.le))
    · by_contra! n
      exact c.not_ge (mul_nonpos_of_nonneg_of_nonpos p.le
        (cos_nonpos_of_pi_div_two_le_of_le n (by linarith [pi_pos])))
  · rintro ⟨p,lo,hi⟩
    exact ⟨⟨mul_pos p (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hi⟩),
      mul_pos p (sin_pos_of_pos_of_lt_pi lo (by linarith [pi_pos]))⟩,
      p,by linarith [pi_pos],by linarith [pi_pos]⟩

theorem quadrant_volume :
    MeasurePreserving polarCoord.symm ((volume.restrict sector).withDensity
      (fun p => ENNReal.ofReal p.1)) (volume.restrict quadrant) := by
  have m : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have c := plane_volume.measurable
  refine ⟨c,?_⟩
  have e := congrArg (fun μ => Measure.restrict μ quadrant) plane_volume.map_eq
  simp only [Measure.restrict_map c m,restrict_withDensity (c m),
    Measure.restrict_restrict (c m),sector_eq] at e
  exact e

#print axioms quadrant_volume

def radialMeasure (n : ℕ) := (volume.restrict (Ioi (0:ℝ))).withDensity
  (fun r => ENNReal.ofReal (r^n))
def angleMeasure := (volume.restrict (Ioo 0 (π/2))).withDensity Angular.density

theorem radial_transfer : MeasurePreserving (fun r : Radius => (r:ℝ)) rad (radialMeasure 3) :=
  density_transfer (measurePreserving_subtype_coe measurableSet_Ioi)
    (w:=fun t : ℝ => ENNReal.ofReal (t^3)) (by fun_prop)

instance radial_sigma (n : ℕ) : SigmaFinite (radialMeasure n) := by
  unfold radialMeasure
  infer_instance

theorem weighted_quadrant :
    MeasurePreserving polarCoord.symm ((radialMeasure 7).prod angleMeasure)
      ((radialMeasure 3).prod (radialMeasure 3)) := by
  let w := fun p : ℝ × ℝ => ENNReal.ofReal (p.1^3) * ENNReal.ofReal (p.2^3)
  have mw : Measurable w := by unfold w; fun_prop
  have t := density_transfer quadrant_volume mw
  unfold radialMeasure angleMeasure
  have m (n : ℕ) : Measurable (fun r : ℝ => ENNReal.ofReal (r^n)) := by fun_prop
  rw [prod_withDensity (m 3) (m 3),Measure.prod_restrict,
    prod_withDensity (m 7) Angular.md,Measure.prod_restrict]
  have eq : ((volume.restrict sector).withDensity
      (fun p => ENNReal.ofReal p.1)).withDensity (fun p => w (polarCoord.symm p)) =
      (volume.restrict sector).withDensity (fun p => ENNReal.ofReal (p.1^7)*Angular.density p.2) := by
    rw [← withDensity_mul _ (show Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1) by fun_prop)
      (show Measurable (fun p => w (polarCoord.symm p)) from mw.comp continuous_polarCoord_symm.measurable)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet sector from
      measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have r : 0 < p.1 := hp.1
    have c := cos_pos_of_mem_Ioo (show p.2 ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hp.2.1,pi_pos],hp.2.2⟩)
    have s := sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.2.2,pi_pos])
    simp only [Pi.mul_apply,w,polarCoord_symm_apply,Angular.density,Coercive.p,sin_two_mul]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [eq] at t
  exact t

#print axioms weighted_quadrant

abbrev Directions := Direction × Direction
def dirMeasure := surf.prod surf
instance : IsFiniteMeasure dirMeasure := by unfold dirMeasure; infer_instance
instance : SigmaFinite angleMeasure := by
  unfold angleMeasure Angular.density
  infer_instance

theorem join_real :
    MeasurePreserving (fun z : Directions × ℝ × ℝ => join z.1 z.2)
      (dirMeasure.prod ((radialMeasure 3).prod (radialMeasure 3))) volume := by
  have m : Measurable (fun z : Directions × ℝ × ℝ => join z.1 z.2) := by
    unfold join; fun_prop
  have h := (MeasurePreserving.id dirMeasure).prod (radial_transfer.prod radial_transfer)
  refine ⟨m,?_⟩
  rw [← h.map_eq,Measure.map_map m h.measurable]
  exact join_preserving.map_eq

def coords (z : Directions × ℝ × ℝ) : Cal.E8 := join z.1 (polarCoord.symm z.2)
def coordMeasure := dirMeasure.prod ((radialMeasure 7).prod angleMeasure)

theorem coords_volume : MeasurePreserving coords coordMeasure volume := by
  have e := join_real.comp ((MeasurePreserving.id dirMeasure).prod weighted_quadrant)
  convert e using 1

#print axioms coords_volume
