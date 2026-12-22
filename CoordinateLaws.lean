import Quadrant
open Real Set Filter Topology MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace Cone.Window
open Cal

theorem dir_norm (d : Direction) : ‖(d:Four)‖ = 1 := by
  simp

theorem coord_norms (d : Directions) {r t : ℝ} (pr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) :
    ‖(blocks (coords (d,r,t))).1‖ = r*cos t ∧ ‖(blocks (coords (d,r,t))).2‖ = r*sin t := by
  have c := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,pi_pos],ht.2⟩)
  have s := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])
  simp [coords,join,norm_smul,abs_of_pos pr,abs_of_pos c,abs_of_pos s]

theorem coord_radius (d : Directions) {r t : ℝ} (pr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) :
    ‖coords (d,r,t)‖ = r := by
  have e := blocks_sq (coords (d,r,t))
  rw [(coord_norms d pr ht).1,(coord_norms d pr ht).2,mul_pow,mul_pow,
    ← mul_add,add_comm (cos t^2),sin_sq_add_cos_sq,mul_one] at e
  nlinarith [norm_nonneg (coords (d,r,t))]

theorem coord_angle (d : Directions) {r t : ℝ} (pr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) :
    angle blocks (coords (d,r,t)) = t := by
  rw [angle,(coord_norms d pr ht).1,(coord_norms d pr ht).2,mul_div_mul_left _ _ pr.ne',
    ← tan_eq_sin_div_cos,arctan_tan (by linarith [ht.1,pi_pos]) ht.2]

theorem coord_regular (d : Directions) {r t : ℝ} (pr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) :
    regular (coords (d,r,t)) := by
  have c := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,pi_pos],ht.2⟩)
  have s := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])
  unfold regular
  constructor
  · apply norm_pos_iff.mp; rw [(coord_norms d pr ht).1]; positivity
  · apply norm_pos_iff.mp; rw [(coord_norms d pr ht).2]; positivity

theorem rad_ae (n : ℕ) : ∀ᵐ r ∂radialMeasure n, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem angle_ae : ∀ᵐ t ∂angleMeasure, t ∈ Ioo 0 (π/2) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem coords_ae : ∀ᵐ z ∂coordMeasure, 0 < z.2.1 ∧ z.2.2 ∈ Ioo 0 (π/2) := by
  have h : ∀ᵐ p ∂(radialMeasure 7).prod angleMeasure, 0 < p.1 ∧ p.2 ∈ Ioo 0 (π/2) :=
    (Measure.quasiMeasurePreserving_fst.ae (rad_ae 7)).and
      (Measure.quasiMeasurePreserving_snd.ae angle_ae)
  exact Measure.quasiMeasurePreserving_snd.ae h

#print axioms coords_ae
