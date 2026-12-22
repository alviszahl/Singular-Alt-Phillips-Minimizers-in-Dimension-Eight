import AngularDivergence
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Rational RealAnalysis

theorem x_deriv (L h : ℝ) : HasDerivAt (X L) (2*S L h) h := by
  unfold X S
  convert (((hasDerivAt_id' h).const_sub L).const_mul 2).cos using 1
  simp
  ring

theorem s_deriv (L h : ℝ) : HasDerivAt (S L) (-2*X L h) h := by
  unfold X S
  convert (((hasDerivAt_id' h).const_sub L).const_mul 2).sin using 1
  simp
  ring

theorem trig (L h : ℝ) : S L h^2 = 1-X L h^2 := by
  unfold S X
  linarith [sin_sq_add_cos_sq (2*(L-h))]

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem normal_unit (h : ℝ) : radialN L h ^ 2 + angularN L h ^ 2 = 1 := by
  have p := a.n_pos h
  rw [radialN,angularN,div_pow,div_pow,← add_div,div_eq_iff (by positivity)]
  rw [norm_sq a.calibration_params.smallAngle,trig]
  unfold R Y
  ring

theorem n_deriv (h : ℝ) :
    HasDerivAt (normalizer L)
      (2*S L h*(49/16*Y L h-X L h)/normalizer L h) h := by
  have p : 0 < R (cos (2*L)) (X L h) := by
    linarith [(lower (x:=X L h) a.calibration_params.smallAngle).1]
  have dx := x_deriv L h
  have e := (((dx.pow 2).const_sub 1).add
    (((dx.sub_const (cos (2*L))).pow 2).const_mul (49/16:ℝ))).sqrt p.ne'
  apply e.congr_deriv
  simp only [normalizer,R,Y,Pi.add_apply,Pi.pow_apply]
  ring

theorem angularN_deriv {h : ℝ} (hp : 0 < S L h) :
    HasDerivAt (angularN L) (nDiv L h-7*radialN L h+drift (L-h)*angularN L h) h := by
  have p := a.n_pos h
  apply ((s_deriv L h).div (a.n_deriv h) p.ne').congr_deriv
  change _ = nDiv L h-7*radialN L h+(6*X L h/S L h)*(S L h/normalizer L h)
  unfold nDiv
  rw [← trig]
  field_simp
  ring

theorem exterior_deriv {h : ℝ} (hh : h ∈ angles L) (neg : h < 0) (hp : 0 < S L h) :
    HasDerivAt (angularD γ L (f L) (v L))
      (bDiv γ L (f L) (v L) h-6*radialD γ L (f L) h+
        drift (L-h)*angularD γ L (f L) (v L) h) h := by
  have p : 0 < 1-amp γ L*Y L h := by linarith [a.ext_denom hh neg.le]
  have dy : HasDerivAt (Y L) (2*S L h) h := (x_deriv L h).sub_const _
  have dv : HasDerivAt (extV γ L) (2*S L h*extV γ L h^2) h := by
    apply ((hasDerivAt_const h (amp γ L)).div
      ((dy.const_mul (amp γ L)).const_sub 1) p.ne').congr_deriv
    unfold extV
    field_simp
    ring
  have e := (s_deriv L h).neg.mul dv
  apply (e.congr_of_eventuallyEq (f₁:=angularD γ L (f L) (v L)) ?_).congr_deriv
  · rw [bDiv,radialD,angularD,if_neg (not_lt.mpr neg.le),if_neg (not_lt.mpr neg.le),
      if_neg (not_lt.mpr neg.le),← trig]
    change _ = _ + (6*X L h/S L h)*(-S L h*extV γ L h)
    simp only [Pi.neg_apply]
    field_simp
    ring
  · filter_upwards [gt_mem_nhds neg] with t ht
    exact if_neg (not_lt.mpr (le_of_lt ht))

#print axioms angularN_deriv
#print axioms exterior_deriv

omit a in
theorem quotient_identity {β ε z j b c d e A H : ℝ} (zp : 0 < z)
    (rel : ε = 2*β-1) (unit : b^2+c^2=1)
    (ed : d=1-b/z) (ee : e=(j-c)/z) :
    ((A*j-(7+(2*β-2)/2)*z-(2*β-2)/(2*z)*(j^2-1) -
      (H-7*b+A*c))*z-(j-c)*j)/z^2 =
      -(H+ε*(b*d+c*e))/z-β*(d^2+e^2)-6*d+A*e := by
  rw [ed,ee,rel]
  field_simp
  linear_combination (1-β)*unit

theorem interior_deriv {h : ℝ} (hh : h ∈ Ioo 0 L) :
    HasDerivAt (angularD γ L (f L) (v L))
      (bDiv γ L (f L) (v L) h-6*radialD γ L (f L) h+
        drift (L-h)*angularD γ L (f L) (v L) h) h := by
  have hp : 0 < S L h := Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.2])
    (by linarith [a.patch.hl,hh.1])
  have p := a.calibration_params
  obtain ⟨pf,pv,df,dv⟩ := inward a.patch.hl p.bpos (by linarith [a.small.high]) a.patch.sol hh
  obtain ⟨dz,_,dj⟩ := transform p.bpos a.patch.expo.2.2 pf pv df dv
  have zp := a.z_pos (Ioo_subset_Ioc_self hh)
  have e := (dj.sub (a.angularN_deriv hp)).div dz zp.ne'
  apply (e.congr_of_eventuallyEq (f₁:=angularD γ L (f L) (v L)) ?_).congr_deriv
  · rw [bDiv,if_pos hh.1,dotD,sqD]
    apply quotient_identity zp (exponents a.small).2.2.2.2.1 (a.normal_unit h)
    · exact if_pos hh.1
    · exact if_pos hh.1
  · filter_upwards [lt_mem_nhds hh.1] with t ht
    exact if_pos ht

#print axioms interior_deriv
