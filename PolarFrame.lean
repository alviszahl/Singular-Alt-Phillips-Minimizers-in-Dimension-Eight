import AngularGreen
open Real Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Window
open Cal Rational Vertex

structure Axes where
  er : E8
  eh : E8
  nr : ‖er‖ = 1
  nh : ‖eh‖ = 1
  ortho : ⟪er,eh⟫ = 0

namespace Axes
variable (E : Axes)
def vec (d e : ℝ) := d • E.er + e • E.eh
theorem dot (b c d e : ℝ) : ⟪E.vec b c,E.vec d e⟫ = b*d+c*e := by
  have q : ⟪E.eh,E.er⟫ = 0 := (real_inner_comm _ _).trans E.ortho
  simp [vec,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    E.ortho,q,E.nr,E.nh]
  ring
theorem sq (d e : ℝ) : ‖E.vec d e‖^2 = d^2+e^2 := by
  rw [← real_inner_self_eq_norm_sq,E.dot]; ring

def N (L h : ℝ) := E.vec (radialN L h) (angularN L h)
def B (γ L : ℝ) (f v : ℝ → ℝ) (r h : ℝ) :=
  r⁻¹ • E.vec (radialD γ L f h) (angularD γ L f v h)

theorem dotNB (γ L : ℝ) (f v : ℝ → ℝ) {r : ℝ} (pr : 0 < r) (h : ℝ) :
    r*⟪E.N L h,E.B γ L f v r h⟫ = dotD γ L f v h := by
  rw [N,B,real_inner_smul_right,E.dot,← mul_assoc,mul_inv_cancel₀ pr.ne',one_mul]
  rfl
theorem normB (γ L : ℝ) (f v : ℝ → ℝ) {r : ℝ} (pr : 0 < r) (h : ℝ) :
    r^2*‖E.B γ L f v r h‖^2 = sqD γ L f v h := by
  rw [B,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,E.sq,← mul_assoc,← mul_pow,mul_inv_cancel₀ pr.ne',one_pow,one_mul]
  rfl
end Axes

def polarValue (γ _L : ℝ) (f : ℝ → ℝ) (r h : ℝ) :=
  if 0 < h then r^beta γ*f h else 0

def polarGrad (E : Axes) (γ _L : ℝ) (f v : ℝ → ℝ) (r h : ℝ) :=
  if 0 < h then r^(beta γ-1) • E.vec (beta γ*f h) (v h) else 0

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem value_scale {r h : ℝ} (pr : 0 < r) (hh : h ∈ Ioc 0 L) :
    Z (beta γ) γ (f L) h * r = beta γ * (polarValue γ L (f L) r h)^(2-m γ) := by
  have p := a.family.pos L a.angle h hh
  rw [polarValue,if_pos hh.1,show 2-m γ = 1-γ/2 by unfold m; ring,
    Real.mul_rpow (Real.rpow_nonneg pr.le _) p.le,← Real.rpow_mul pr.le,
    a.patch.expo.2.2,Real.rpow_one,Z]
  ring

theorem grad_formula (E : Axes) {r h : ℝ} (pr : 0 < r) (hh : h ∈ Ioc 0 L) :
    polarGrad E γ L (f L) (v L) r h =
      W (m γ-1) (polarValue γ L (f L) r h) •
        (E.N L h + (Z (beta γ) γ (f L) h*r) • E.B γ L (f L) (v L) r h) := by
  have z := a.z_pos hh
  have p := a.family.pos L a.angle h hh
  have q := a.patch.expo.2.2
  have e : E.N L h + (Z (beta γ) γ (f L) h*r) • E.B γ L (f L) (v L) r h =
      E.vec (Z (beta γ) γ (f L) h) (V γ (f L) (v L) h) := by
    rw [Axes.B,smul_smul,mul_assoc,mul_inv_cancel₀ pr.ne',mul_one,Axes.N,Axes.vec,Axes.vec,
      Axes.vec,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul]
    congr 2
    · rw [radialD,if_pos hh.1]; field_simp; ring
    · rw [angularD,if_pos hh.1]; field_simp; ring
  rw [e,polarGrad,polarValue,if_pos hh.1,if_pos hh.1,W,if_pos (by positivity),
    show m γ-1=γ/2 by unfold m; ring,Real.mul_rpow (Real.rpow_nonneg pr.le _) p.le,
    ← Real.rpow_mul pr.le,show beta γ*(γ/2)=beta γ-1 by linarith, mul_smul]
  congr 1
  rw [Axes.vec,Axes.vec,smul_add,smul_smul,smul_smul,Z,V]
  have b : f L h ^ (γ/2) * f L h ^ (1-γ/2) = f L h := by
    rw [← Real.rpow_add p,show γ/2+(1-γ/2)=1 by ring,Real.rpow_one]
  have c : f L h ^ (γ/2) * f L h ^ (-γ/2) = 1 := by
    rw [← Real.rpow_add p,show γ/2+-γ/2=0 by ring,Real.rpow_zero]
  rw [mul_left_comm _ (beta γ),b,mul_left_comm _ (v L h),c,mul_one]

theorem link (E : Axes) {r h : ℝ} (pr : 0 < r) (hh : h ∈ Ioo (L-π/2) L) :
    Link (Forward s.enlarge γ L (f L) (v L)) (beta γ) (m γ) (cos (2*L)) (amp γ L)
      s.enlarge.K r (X L h) (normalizer L h) (nDiv L h/r) (bDiv γ L (f L) (v L) h/r^2)
      (polarValue γ L (f L) r h) (E.N L h) (E.B γ L (f L) (v L) r h)
      (polarGrad E γ L (f L) (v L) r h) := by
  have p := a.calibration_params
  have tr := trig L h
  have ps : 0 < S L h := Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.2]) (by linarith [hh.1])
  have unit : ‖E.N L h‖ = 1 := by
    have e : ‖E.N L h‖^2 = 1 := (E.sq _ _).trans (a.normal_unit h)
    nlinarith [norm_nonneg (E.N L h)]
  refine ⟨pr,by nlinarith [sq_nonneg (S L h)],a.n_pos h,norm_sq p.smallAngle,unit,
    mul_div_cancel₀ _ pr.ne',?_,?_⟩
  · intro hy
    have ph : 0 < h := by
      by_contra! e
      have t : X L h ≤ cos (2*L) := Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [a.angle.1,pi_pos]) (by linarith [hh.1]) (by linarith)
      exact hy.not_ge t
    have hm : h ∈ Ioc 0 L := ⟨ph,hh.2.le⟩
    have fp := a.family.pos L a.angle h hm
    have zp := a.z_pos hm
    have vp := (inward a.patch.hl p.bpos (by linarith [a.small.high]) a.patch.sol
      (show h ∈ Ioo 0 L from ⟨ph,hh.2⟩)).2.1
    have k : 32 ≤ s.enlarge.K := le_max_of_le_left (by linarith [s.hk])
    have cmp := a.patch.z_scale hm
    refine ⟨Z (beta γ) γ (f L) h,V γ (f L) (v L) h,S L h,sin (2*L),
      by rw [polarValue,if_pos ph]; positivity,zp,
      mul_nonneg vp.le (Real.rpow_nonneg fp.le _),ps.le,a.sin_pos.le,tr,
      by linarith [sin_sq_add_cos_sq (2*L)],
      cmp.1.trans (mul_le_mul_of_nonneg_right k zp.le),
      cmp.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hy.le)),
      a.value_scale pr hm,a.grad_formula E pr hm,?_,?_,a.forward hm⟩
    · rw [mul_div_cancel₀ _ pr.ne',mul_div_cancel₀ _ (sq_pos_of_pos pr).ne',E.dotNB _ _ _ _ pr,
        E.normB _ _ _ _ pr,bDiv,if_pos ph,(exponents a.small).2.2.2.2.1]
      field_simp
      ring
    · rw [E.dotNB _ _ _ _ pr,a.n_dot,a.dot_formula hm]
      rfl
  · intro hy
    have nh : ¬0 < h := fun ph => hy.not_gt (sub_pos.mp
      (Barrier.psi_pos a.patch.hl (show L-h ∈ Ico 0 L from
        ⟨by linarith [hh.2],by linarith⟩)))
    rw [E.dotNB _ _ _ _ pr,a.n_dot,E.normB _ _ _ _ pr,mul_div_cancel₀ _ (sq_pos_of_pos pr).ne']
    simp only [polarValue,polarGrad,radialD,angularD,sqD,bDiv,if_neg nh,extV,Y]
    refine ⟨trivial,trivial,?_,trivial,?_⟩
    · rw [← tr]; ring
    · rw [← tr]; ring

theorem polar_calibration (E : Axes) {r h : ℝ} (pr : 0 < r) (hh : h ∈ Ioo (L-π/2) L) :
    Calibrates (beta γ) (m γ) (s.enlarge.κ/r^2) (nDiv L h/r) (bDiv γ L (f L) (v L) h/r^2)
      (polarValue γ L (f L) r h) (E.N L h) (E.B γ L (f L) (v L) r h)
      (polarGrad E γ L (f L) (v L) r h) :=
  calibrate a.calibration_params (toPolar a.calibration_params s.enlarge.hk s.enlarge.hk
    (supply a.enlarged a.larger a.angle a.zero) (a.link E pr hh))

#print axioms polar_calibration
