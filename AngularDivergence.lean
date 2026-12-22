import UpperJet
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Rational

def nDiv (L h : ℝ) :=
  7*radialN L h-8*X L h/normalizer L h-
    2*(1-X L h^2)*((49/16)*Y L h-X L h)/normalizer L h^3

def extV (γ L h : ℝ) := amp γ L/(1-amp γ L*Y L h)
def dotD (γ L : ℝ) (f v : ℝ → ℝ) (h : ℝ) :=
  radialN L h*radialD γ L f h + angularN L h*angularD γ L f v h
def sqD (γ L : ℝ) (f v : ℝ → ℝ) (h : ℝ) :=
  radialD γ L f h ^ 2 + angularD γ L f v h ^ 2
def bDiv (γ L : ℝ) (f v : ℝ → ℝ) (h : ℝ) :=
  if 0 < h then
    -(nDiv L h + eps γ*dotD γ L f v h)/Z (beta γ) γ f h - beta γ*sqD γ L f v h
  else -15+8*X L h*extV γ L h-2*(1-X L h^2)*extV γ L h^2

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem nDiv_cont : Continuous (nDiv L) := by
  have cn := normalizer_cont L
  have nz := fun h => (a.n_pos h).ne'
  have cx : Continuous (X L) := by unfold X; fun_prop
  have cy : Continuous (Y L) := by unfold Y X; fun_prop
  unfold nDiv radialN
  fun_prop (disch := intro h; have := a.n_pos h; positivity)

theorem n_dot (h : ℝ) :
    normalizer L h * dotD γ L (f L) (v L) h =
    7/4*Y L h*radialD γ L (f L) h + S L h*angularD γ L (f L) (v L) h := by
  have := a.n_pos h
  unfold dotD radialN angularN
  field_simp

theorem j_identity (h : ℝ) :
    normalizer L h * (nDiv L h + eps γ * dotD γ L (f L) (v L) h) =
      Y L h * G (cos (2*L)) (X L h) +
        eps γ * (normalizer L h * dotD γ L (f L) (v L) h + amp γ L * sin (2*L)^2) := by
  have e : normalizer L h*nDiv L h = Y L h*G (cos (2*L)) (X L h)-6*cos (2*L) :=
    divergence (a.n_pos h) (norm_sq a.calibration_params.smallAngle)
  have b := a.calibration_params.balance
  rw [show sin (2*L)^2 = 1-cos (2*L)^2 by linarith [sin_sq_add_cos_sq (2*L)]]
  unfold eps
  linarith only [b,e]

theorem j_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc 0 L,
      (nDiv L h + eps γ * dotD γ L (f L) (v L) h) / Z (beta γ) γ (f L) h ≤ C := by
  obtain ⟨B,pb,hB⟩ := a.dot_upper
  have g : Continuous (fun h => G (cos (2*L)) (X L h)) := by
    unfold G
    have c : Continuous (X L) := by unfold X; fun_prop
    have r : Continuous (fun h => R (cos (2*L)) (X L h)) := by unfold R; fun_prop
    fun_prop (disch := intro h; linarith [(lower (x:=X L h) a.calibration_params.smallAngle).1])
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (g.continuousOn (s:=Icc 0 L))
  have pe := (exponents a.small).2.2.2.2.2.1
  let U := max D 1 + eps γ*B
  have pu : 0 < U := by unfold U; positivity
  refine ⟨64*U,by positivity,?_⟩
  intro h hh
  have y : 0 < Y L h := Barrier.psi_pos a.patch.hl
    (show L-h ∈ Ico 0 L from ⟨by linarith [hh.2],by linarith [hh.1]⟩)
  have lo := (norm_bounds a.calibration_params.smallAngle
    (show X L h^2 ≤ 1 by unfold X; nlinarith [sin_sq_add_cos_sq (2*(L-h)),sq_nonneg (sin (2*(L-h)))])
    (a.n_pos h) (norm_sq a.calibration_params.smallAngle)).1
  have gu : G (cos (2*L)) (X L h) ≤ max D 1 :=
    le_max_of_le_left ((le_abs_self _).trans (hD h (Ioc_subset_Icc_self hh)))
  rw [div_le_iff₀ (a.z_pos hh)]
  apply (mul_le_mul_iff_right₀ (a.n_pos h)).mp
  rw [a.j_identity,a.n_dot]
  have cmp : Y L h ≤ 32 * Z (beta γ) γ (f L) h := (a.patch.z_scale hh).1
  have e : Y L h * G (cos (2*L)) (X L h) + eps γ *
      (7/4*Y L h*radialD γ L (f L) h + S L h*angularD γ L (f L) (v L) h +
        amp γ L*sin (2*L)^2) ≤ Y L h * U := by
    unfold U
    linarith only [mul_le_mul_of_nonneg_left gu y.le,mul_le_mul_of_nonneg_left (hB h hh) pe.le]
  linarith only [e,mul_le_mul_of_nonneg_right cmp pu.le,
    mul_le_mul_of_nonneg_right lo (mul_pos pu (a.z_pos hh)).le]

#print axioms j_upper

theorem j_lower {h : ℝ} (hh : h ∈ Ioo 0 L) :
    0 ≤ (nDiv L h + eps γ * dotD γ L (f L) (v L) h) / Z (beta γ) γ (f L) h := by
  have hl := Ioo_subset_Ioc_self hh
  have p := a.calibration_params
  have z := a.z_pos hl
  have t : sin (2*L)^2 = 1-cos (2*L)^2 := by linarith [sin_sq_add_cos_sq (2*L)]
  have e : S L h^2 = 1-X L h^2 := by unfold S X; linarith [sin_sq_add_cos_sq (2*(L-h))]
  have y : 0 < Y L h := Barrier.psi_pos a.patch.hl
    (show L-h ∈ Ico 0 L from ⟨by linarith [hh.2],by linarith [hh.1]⟩)
  have ps : 0 ≤ S L h := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hh.2]) (by linarith [a.patch.hl,hh.1])
  have v0 := (inward a.patch.hl p.bpos (by linarith [a.small.high]) a.patch.sol hh).2.1
  have j0 : 0 ≤ V γ (f L) (v L) h := mul_nonneg v0.le
    (Real.rpow_nonneg (a.family.pos L a.angle h hl).le _)
  have inv := supply a.enlarged a.larger a.angle a.zero _ _ _ (a.forward hl)
  have jet := Rational.speed a.patch.expo.1 p.bmax p.nonneg a.sin_pos.le
    (by linarith [sq_nonneg (cos (2*L))]) s.enlarge.hk z j0 inv
  have k : 32 ≤ s.enlarge.K := le_max_of_le_left (by linarith [s.hk])
  have kp : 0 < s.enlarge.K := by linarith
  have c := a.patch.z_scale hl
  have db := dot_bound p.smallAngle (sub_pos.mp y) ps a.sin_pos.le e t (a.n_pos h)
    (norm_sq p.smallAngle) p.nonneg (by unfold Hbound Jerr; positivity) z
    (c.1.trans (mul_le_mul_of_nonneg_right k z.le))
    (c.2.trans (mul_le_mul_of_nonneg_right (by linarith) y.le)) jet
  apply div_nonneg _ z.le
  apply nonneg_of_mul_nonneg_right _ (a.n_pos h)
  rw [a.j_identity,a.n_dot,a.dot_formula hl,t]
  have pe := (exponents a.small).2.2.2.2.2.1
  have b : eps γ*Mbound s.enlarge.K s.enlarge.K (amp γ L) ≤ 1/32 := p.smallIn
  have g := (lower (x:=X L h) p.smallAngle).2
  unfold Mbound at b
  unfold Y at *
  linarith only [mul_le_mul_of_nonneg_left db pe.le,mul_le_mul_of_nonneg_right b y.le,
    mul_le_mul_of_nonneg_left g y.le,y]

#print axioms j_lower

theorem bDiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ angles L, |bDiv γ L (f L) (v L) h| ≤ C := by
  obtain ⟨A,pa,ha⟩ := a.j_upper
  have c : ContinuousOn (fun h => beta γ * sqD γ L (f L) (v L) h) (angles L) :=
    continuousOn_const.mul ((a.fields_cont.1.pow 2).add (a.fields_cont.2.pow 2))
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  have cx : Continuous (X L) := by unfold X; fun_prop
  have cy : Continuous (Y L) := by unfold Y X; fun_prop
  have cv : ContinuousOn (extV γ L) (Icc (L-π/2) 0) := by
    apply continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul cy.continuousOn))
    intro x hx
    have l : 0 < L := by linarith [a.angle.1,pi_pos]
    linarith [a.ext_denom ⟨hx.1,hx.2.trans l.le⟩ hx.2]
  have co : ContinuousOn (fun h => -15+8*X L h*extV γ L h-2*(1-X L h^2)*extV γ L h^2)
      (Icc (L-π/2) 0) :=
    (continuousOn_const.add ((continuousOn_const.mul cx.continuousOn).mul cv)).sub
      ((continuousOn_const.mul (continuousOn_const.sub (cx.continuousOn.pow 2))).mul (cv.pow 2))
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn co
  let C := max 1 (max D (A+B))
  refine ⟨max C |bDiv γ L (f L) (v L) L|,lt_max_of_lt_left
    (lt_max_of_lt_left zero_lt_one),?_⟩
  intro h hh
  rcases hh.2.eq_or_lt with e|lt
  · subst h; exact le_max_right _ _
  apply le_max_of_le_left
  apply le_max_of_le_right
  unfold bDiv
  split
  · rename_i ph
    apply le_max_of_le_right
    rw [neg_div]
    apply le_trans (abs_sub _ _)
    rw [abs_neg,abs_of_nonneg (a.j_lower ⟨ph,lt⟩)]
    exact add_le_add (ha h ⟨ph,lt.le⟩) (hb h hh)
  · rename_i nh
    exact le_max_of_le_left (hd h ⟨hh.1,le_of_not_gt nh⟩)

#print axioms bDiv_bound
