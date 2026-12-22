import FieldBound
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Rational

theorem jet_upper {j z M C : ℝ} (hz : 0 < z) (hm : 0 ≤ M)
    (e : |j^2-1+2*C*z| ≤ M*z^2) :
    (j-1)/z ≤ -C+M*z := by
  rw [div_le_iff₀ hz]
  nlinarith [(abs_le.mp e).2,mul_nonneg hm (sq_nonneg z),sq_nonneg (j-1)]

theorem trig_upper {x a s t : ℝ} (hx : x^2 ≤ 1) (ha : a^2 ≤ 1/100)
    (hs : s^2 = 1-x^2) (ht : t^2 = 1-a^2) (ps : 0 ≤ s) (pt : 0 ≤ t)
    (h : a < x) : t-s ≤ 4*(x-a) := by
  have p : 1/2 ≤ t := by nlinarith
  have k : x+a ≤ 2 := by nlinarith
  by_cases l : t ≤ s
  · linarith
  have e : (t-s)*(t+s) = (x-a)*(x+a) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_left (show 1/2 ≤ t+s by linarith) (sub_nonneg.mpr (le_of_not_ge l))]

theorem interior_upper {x a s t n z j P M : ℝ} (hx : x^2 ≤ 1) (ha : a^2 ≤ 1/100)
    (hs : s^2 = 1-x^2) (ht : t^2 = 1-a^2) (ps : 0 ≤ s) (pt : 0 ≤ t)
    (h : a < x) (hn : 0 < n) (eq : n^2 = R a x)
    (hz : 0 < z) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (cmp : z ≤ 4*(x-a)) (e : |j^2-1+2*(P*t)*z| ≤ M*z^2) :
    (7/4)*(x-a)+(s*j-n)/z + P*t^2 ≤ (2+4*P+4*M)*(x-a) := by
  have ns : s ≤ n := by unfold R at eq; nlinarith [sq_nonneg (x-a)]
  have ub := jet_upper hz hm e
  have aux : (s*j-n)/z ≤ s*((j-1)/z) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hz.le
  have st := trig_upper hx ha hs ht ps pt h
  have ts : t ≤ 1 := by nlinarith [sq_nonneg a]
  have ss : s ≤ 1 := by nlinarith [sq_nonneg x]
  have q : P*t*(t-s) ≤ P*(4*(x-a)) :=
    (mul_le_mul_of_nonneg_left st (mul_nonneg hp pt)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp ts) (by linarith))
  have k : s*(M*z) ≤ M*(4*(x-a)) :=
    (mul_le_of_le_one_left (mul_nonneg hm hz.le) ss).trans (mul_le_mul_of_nonneg_left cmp hm)
  linarith only [aux,mul_le_mul_of_nonneg_left ub ps,q,k,h]

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem dot_formula {h : ℝ} (hh : h ∈ Ioc 0 L) :
    let z := Z (beta γ) γ (f L) h
    let j := V γ (f L) (v L) h
    7/4*Y L h*radialD γ L (f L) h + S L h*angularD γ L (f L) (v L) h =
      7/4*Y L h + (S L h*j-normalizer L h)/z := by
  intro z j
  have zn : 0 < z := a.z_pos hh
  have nn := a.n_pos h
  have e : normalizer L h ^ 2 = S L h ^ 2 + 49/16*Y L h^2 := by
    rw [norm_sq a.calibration_params.smallAngle]
    unfold R S Y X
    linarith [sin_sq_add_cos_sq (2*(L-h))]
  rw [radialD,angularD,if_pos hh.1,if_pos hh.1,radialN,angularN]
  change 7/4*Y L h*(1-7/4*Y L h/normalizer L h/z) +
    S L h*((j-S L h/normalizer L h)/z) = _
  field_simp
  linarith only [e]

theorem dot_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ h ∈ Ioc 0 L,
      7/4*Y L h*radialD γ L (f L) h + S L h*angularD γ L (f L) (v L) h +
        amp γ L*sin (2*L)^2 ≤ B*Y L h := by
  let M := Jerr s.enlarge.K
  have pm : 0 < M := by
    have k : 0 < s.enlarge.K := by linarith [s.enlarge.hk]
    unfold M Jerr
    positivity
  let P := amp γ L
  have pp : 0 ≤ P := a.calibration_params.nonneg
  obtain ⟨D,pd,bd⟩ := a.fields_bounded
  let B := max (2+4*P+4*M) ((5*D+P)*(32*M))
  refine ⟨B,lt_max_of_lt_left (by positivity),?_⟩
  intro h hh
  have y : 0 < Y L h := Barrier.psi_pos a.patch.hl
    (show L-h ∈ Ico 0 L from ⟨by linarith [hh.2],by linarith [hh.1]⟩)
  have z := a.patch.z_scale hh
  let u := Z (beta γ) γ (f L) h
  have c : u ≤ 4*Y L h := z.2
  have p : 0 < u := a.z_pos hh
  have ps : 0 ≤ S L h := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hh.2]) (by linarith [a.patch.hl,hh.1])
  have tr : S L h ^ 2 = 1-X L h ^ 2 := by unfold S X; linarith [sin_sq_add_cos_sq (2*(L-h))]
  have t : sin (2*L)^2 = 1-cos (2*L)^2 := by linarith [sin_sq_add_cos_sq (2*L)]
  by_cases near : M * u^2 < 1
  · rw [a.dot_formula hh]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) y.le)
    exact interior_upper (by nlinarith [sq_nonneg (S L h)]) a.calibration_params.smallAngle
      tr t ps a.sin_pos.le (sub_pos.mp y) (a.n_pos h) (norm_sq a.calibration_params.smallAngle)
      p pm.le pp c (by rw [← mul_assoc (2:ℝ)]; exact a.jet hh near)
  · have yl : Y L h ≤ 2 := by
      unfold Y X
      linarith [cos_le_one (2*(L-h)),neg_one_le_cos (2*L)]
    have uy : 1 ≤ 32*M*Y L h := by
      have u8 : u ≤ 8 := by linarith
      linarith only [not_lt.mp near,mul_le_mul_of_nonneg_left
        (show u^2 ≤ 32*Y L h by nlinarith) pm.le]
    have e := bd h ⟨by linarith [a.patch.hl,hh.1],hh.2⟩
    have rd : radialD γ L (f L) h ≤ D := by
      linarith [le_abs_self (radialD γ L (f L) h), abs_nonneg (angularD γ L (f L) (v L) h)]
    have ad : angularD γ L (f L) (v L) h ≤ D := by
      linarith [le_abs_self (angularD γ L (f L) (v L) h),abs_nonneg (radialD γ L (f L) h)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) y.le)
    change _ + P*sin (2*L)^2 ≤ _
    have sl : S L h ≤ 1 := sin_le_one _
    linarith only [mul_le_mul_of_nonneg_left uy (show 0 ≤ 5*D+P by positivity),
      mul_le_mul_of_nonneg_left rd y.le,mul_le_mul_of_nonneg_left ad ps,
      mul_le_mul_of_nonneg_right yl pd.le,mul_le_mul_of_nonneg_right sl pd.le,
      mul_le_mul_of_nonneg_left (show sin (2*L)^2 ≤ 1 by linarith [sq_nonneg (cos (2*L))]) pp,pd]

#print axioms dot_upper
