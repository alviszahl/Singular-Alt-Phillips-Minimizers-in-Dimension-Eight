import PolarFrame
open Real Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Window
open Cal

def regular (x : E8) := (blocks x).1 ≠ 0 ∧ (blocks x).2 ≠ 0

theorem regular_ae : ∀ᵐ x : E8 ∂volume, regular x := by
  let l : E8 →ₗ[ℝ] Four := (LinearMap.fst ℝ Four Four).comp blocks.toLinearMap
  let r : E8 →ₗ[ℝ] Four := (LinearMap.snd ℝ Four Four).comp blocks.toLinearMap
  obtain ⟨v,hv⟩ := exists_ne (0:Four)
  have zero (q : E8 →ₗ[ℝ] Four) (y : E8) (hy : q y = v) : ∀ᵐ x ∂volume, q x ≠ 0 := by
    have k : LinearMap.ker q ≠ ⊤ := by
      intro e
      have m : y ∈ LinearMap.ker q := e.symm ▸ Submodule.mem_top
      exact hv (hy.symm.trans (LinearMap.mem_ker.mp m))
    rw [ae_iff]
    simpa [Set.ext_iff] using Measure.addHaar_submodule volume (LinearMap.ker q) k
  exact (zero l (blocks.symm (v,0)) (by simp [l])).and
    (zero r (blocks.symm (0,v)) (by simp [r]))

def radial (x : E8) := ‖x‖⁻¹ • x
def angular (x : E8) := blocks.symm
  (sin (angle blocks x) • (‖(blocks x).1‖⁻¹ • (blocks x).1),
  -cos (angle blocks x) • (‖(blocks x).2‖⁻¹ • (blocks x).2))

theorem block_inner (x y : E8) : ⟪x,y⟫ =
    ⟪(blocks x).1,(blocks y).1⟫ + ⟪(blocks x).2,(blocks y).2⟫ := by
  have e := blocks_sq (x+y)
  rw [map_add,Prod.fst_add,Prod.snd_add,norm_add_sq_real,norm_add_sq_real,norm_add_sq_real] at e
  linarith [blocks_sq x,blocks_sq y]

namespace regular
variable {x : E8} (hx : regular x)
include hx

theorem positive : 0 < ‖x‖ := norm_pos_iff.mpr (fun e => hx.1 (by simp [e]))

theorem bounds : angle blocks x ∈ Ioo 0 (π/2) :=
  ⟨Real.arctan_pos.mpr (div_pos (norm_pos_iff.mpr hx.2) (norm_pos_iff.mpr hx.1)),
    arctan_lt_pi_div_two _⟩

theorem radii : cos (angle blocks x)*‖x‖ = ‖(blocks x).1‖ ∧
    sin (angle blocks x)*‖x‖ = ‖(blocks x).2‖ := by
  have p := norm_pos_iff.mpr hx.1
  have q := hx.positive
  have a : √(1+(‖(blocks x).2‖/‖(blocks x).1‖)^2) = ‖x‖/‖(blocks x).1‖ := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    field_simp
    linarith [blocks_sq x]
  unfold angle
  rw [cos_arctan,sin_arctan,a]
  constructor <;> field_simp

theorem orthogonal : ⟪radial x,angular x⟫ = 0 := by
  have p := norm_pos_iff.mpr hx.1
  have q := norm_pos_iff.mpr hx.2
  rw [radial,real_inner_smul_left,block_inner,angular,blocks.apply_symm_apply]
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have e : sin (angle blocks x)*‖(blocks x).1‖ = cos (angle blocks x)*‖(blocks x).2‖ := by
    rw [← hx.radii.1,← hx.radii.2]; ring
  rw [show ‖(blocks x).1‖⁻¹*‖(blocks x).1‖^2 = ‖(blocks x).1‖ by field_simp,
    show ‖(blocks x).2‖⁻¹*‖(blocks x).2‖^2 = ‖(blocks x).2‖ by field_simp,e]
  ring

theorem angular_unit : ‖angular x‖ = 1 := by
  have e := blocks_sq (angular x)
  rw [angular,blocks.apply_symm_apply] at e
  simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.1),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2),
    mul_one,sq_abs,neg_sq,sin_sq_add_cos_sq] at e
  change ‖angular x‖^2 = 1 at e
  nlinarith [norm_nonneg (angular x)]

def axes (h : regular x) : Axes :=
  ⟨radial x,angular x,by simp [radial,norm_smul,h.positive.ne'],h.angular_unit,h.orthogonal⟩

theorem phase_iff {L : ℝ} (pl : 0 < L) (el : L < π/2) :
    x ∈ phase blocks L ↔ 0 < L-angle blocks x := by
  have p := norm_pos_iff.mpr hx.1
  change ‖(blocks x).2‖ < tan L*‖(blocks x).1‖ ↔ _
  rw [← div_lt_iff₀ p,← arctan_lt_arctan_iff,arctan_tan (by linarith [pi_pos]) el]
  exact sub_pos.symm

end regular

def distanceAngle (L : ℝ) (x : E8) := L-angle blocks x
def combine (x : E8) (b c : ℝ) := b • radial x + c • angular x
def normalField (L : ℝ) (x : E8) :=
  combine x (radialN L (distanceAngle L x)) (angularN L (distanceAngle L x))
def correctionField (γ L : ℝ) (f v : ℝ → ℝ) (x : E8) :=
  ‖x‖⁻¹ • combine x (radialD γ L f (distanceAngle L x)) (angularD γ L f v (distanceAngle L x))
def gradientField (γ L : ℝ) (f v : ℝ → ℝ) (x : E8) :=
  if 0 < distanceAngle L x then ‖x‖^(beta γ-1) • combine x
    (beta γ*f (distanceAngle L x)) (v (distanceAngle L x)) else 0
def normalSource (L : ℝ) (x : E8) := nDiv L (distanceAngle L x)/‖x‖
def correctionSource (γ L : ℝ) (f v : ℝ → ℝ) (x : E8) :=
  bDiv γ L f v (distanceAngle L x)/‖x‖^2

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem physical_value {x : E8} (hx : regular x) :
    candidate blocks γ L (f L) x = polarValue γ L (f L) ‖x‖ (distanceAngle L x) := by
  simp only [candidate,lift,polarValue,distanceAngle,
    hx.phase_iff (by linarith [a.angle.1,pi_pos] : 0 < L) a.patch.hl]

theorem calibration_ae :
    ∀ᵐ x : E8 ∂volume, Calibrates (beta γ) (m γ) (s.enlarge.κ/‖x‖^2)
      (normalSource L x) (correctionSource γ L (f L) (v L) x)
      (candidate blocks γ L (f L) x) (normalField L x)
      (correctionField γ L (f L) (v L) x) (gradientField γ L (f L) (v L) x) := by
  filter_upwards [regular_ae] with x hx
  rw [a.physical_value hx]
  have hh : distanceAngle L x ∈ Ioo (L-π/2) L :=
    ⟨sub_lt_sub_left hx.bounds.2 _,sub_lt_self _ hx.bounds.1⟩
  exact a.polar_calibration hx.axes hx.positive hh

#print axioms regular_ae
#print axioms calibration_ae
