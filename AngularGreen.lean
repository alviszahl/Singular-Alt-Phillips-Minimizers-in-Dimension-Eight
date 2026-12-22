import FieldODE
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Cone.Window
open RealAnalysis Coercive

def weight (L h : ℝ) := p (L-h)

theorem weight_smooth (L : ℝ) : Continuous (weight L) := by
  unfold weight p; fun_prop

theorem inward_weight {L h : ℝ} (hh : h ∈ Ioo (L-π/2) L) :
    HasDerivAt (weight L) (-drift (L-h)*weight L h) h := by
  have ht : L-h ∈ Ioo 0 (π/2) := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  apply ((weight_deriv ht).2.comp h ((hasDerivAt_id' h).const_sub L)).congr_deriv
  unfold weight
  ring

theorem angular_ibp {L k : ℝ} (hl : 0 < L) (hu : L < π/2) {d e A : ℝ → ℝ}
    (cd : ContinuousOn d (angles L)) (ce : ContinuousOn e (angles L))
    (ia : IntegrableOn A (angles L))
    (de : ∀ h ∈ Ioo (L-π/2) L, h ≠ 0 →
      HasDerivAt e (A h-k*d h+drift (L-h)*e h) h)
    {φ g : ℝ → ℝ} (cf : Continuous φ) (cg : Continuous g) (df : ∀ h, HasDerivAt φ (g h) h) :
    (∫ h in (L-π/2)..L, weight L h*((A h-k*d h)*φ h+e h*g h)) = 0 := by
  let D := fun h => weight L h*((A h-k*d h)*φ h+e h*g h)
  let F := fun h => weight L h * e h * φ h
  have b : L-π/2 < 0 := by linarith
  have q := b.trans hl
  have cw := (weight_smooth L).continuousOn (s:=angles L)
  have c : ContinuousOn F (angles L) := (cw.mul ce).mul cf.continuousOn
  have u : uIcc (L-π/2) L = angles L := uIcc_of_le q.le
  have i : IntervalIntegrable D volume (L-π/2) L := by
    have a : IntervalIntegrable A volume (L-π/2) L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le q.le).mpr (ia.mono_set Ioc_subset_Icc_self)
    rw [← u] at cw cd ce
    exact (((a.sub (cd.intervalIntegrable.const_mul k)).mul_continuousOn cf.continuousOn).add
      (ce.intervalIntegrable.mul_continuousOn cg.continuousOn)).continuousOn_mul cw
  have der : ∀ h ∈ Ioo (L-π/2) L, h ≠ 0 → HasDerivAt F (D h) h := by
    intro h hh hn
    apply (((inward_weight hh).mul (de h hh hn)).mul (df h)).congr_deriv
    rw [Pi.mul_apply]
    unfold D
    ring
  have left : Icc (L-π/2) 0 ⊆ angles L := Icc_subset_Icc_right hl.le
  have right : Icc 0 L ⊆ angles L := Icc_subset_Icc_left b.le
  have il := i.mono_set (c:=L-π/2) (d:=0) (by rw [u,uIcc_of_le b.le]; exact left)
  have ir := i.mono_set (c:=0) (d:=L) (by rw [u,uIcc_of_le hl.le]; exact right)
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le b.le (c.mono left)
    (fun h hh => der h ⟨hh.1,hh.2.trans hl⟩ hh.2.ne) il
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le (c.mono right)
    (fun h hh => der h ⟨b.trans hh.1,hh.2⟩ hh.1.ne') ir
  change (∫ h in (L-π/2)..L, D h) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir,l,r]
  simp [F,weight,p,show 2*(π/2)=π by ring]

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem bDiv_int : IntegrableOn (bDiv γ L (f L) (v L)) (angles L) := by
  obtain ⟨C,_,b⟩ := a.bDiv_bound
  have c : ContinuousOn (dotD γ L (f L) (v L)) (angles L) := by
    have cr : Continuous (radialN L) := by
      unfold radialN
      exact (continuous_const.mul (by unfold Y X; fun_prop)).div (normalizer_cont L)
        (fun h => (a.n_pos h).ne')
    have ca : Continuous (angularN L) :=
      (show Continuous (S L) by unfold S; fun_prop).div (normalizer_cont L) (fun h => (a.n_pos h).ne')
    exact (cr.continuousOn.mul a.fields_cont.1).add (ca.continuousOn.mul a.fields_cont.2)
  have sq : ContinuousOn (sqD γ L (f L) (v L)) (angles L) :=
    (a.fields_cont.1.pow 2).add (a.fields_cont.2.pow 2)
  have mf : MeasurableSet (angles L) := measurableSet_Icc
  have mz : AEMeasurable (Z (beta γ) γ (f L)) (volume.restrict (Ioc 0 L)) :=
    (continuousOn_const.mul ((a.values_cont.1.mono Ioc_subset_Icc_self).rpow_const
      (p:=1-γ/2) (fun h hh => .inl (a.family.pos L a.angle h hh).ne'))).aemeasurable measurableSet_Ioc
  let z := (Ioc 0 L).indicator (Z (beta γ) γ (f L))
  have zm : AEMeasurable z volume := (aemeasurable_indicator_iff measurableSet_Ioc).mpr mz
  have cx : Measurable (X L) := by unfold X; fun_prop
  have cv : Measurable (extV γ L) := by unfold extV Y X; fun_prop
  have ma : AEMeasurable (fun h => -(nDiv L h + eps γ*dotD γ L (f L) (v L) h)/z h -
      beta γ*sqD γ L (f L) (v L) h) (volume.restrict (angles L)) :=
    (((a.nDiv_cont.aemeasurable.add (aemeasurable_const.mul (c.aemeasurable mf))).neg.div
      zm.restrict).sub (aemeasurable_const.mul (sq.aemeasurable mf)))
  apply IntegrableOn.of_bound measure_Icc_lt_top _ C
  · filter_upwards [ae_restrict_mem mf] with h hh using b h hh
  have mb : Measurable (fun h => -15+8*X L h*extV γ L h-2*(1-X L h^2)*extV γ L h^2) := by fun_prop
  classical
  obtain ⟨g,mg,eg⟩ := ma
  apply (mg.piecewise (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi) mb).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem mf,eg] with h hh he
  by_cases ph : 0 < h
  · simp [piecewise,bDiv,ph,← he,z,hh.2]
  · simp [piecewise,bDiv,ph]
  · exact Classical.decPred _

theorem greenB {φ g : ℝ → ℝ} (cf : Continuous φ) (cg : Continuous g)
    (df : ∀ h, HasDerivAt φ (g h) h) :
    (∫ h in (L-π/2)..L, weight L h*((bDiv γ L (f L) (v L) h-6*radialD γ L (f L) h)*φ h+
      angularD γ L (f L) (v L) h*g h)) = 0 := by
  apply angular_ibp (by linarith [a.angle.1,pi_pos]) a.patch.hl a.fields_cont.1 a.fields_cont.2
    a.bDiv_int _ cf cg df
  intro h hh hn
  rcases lt_or_gt_of_ne hn with e|e
  · exact a.exterior_deriv (Ioo_subset_Icc_self hh) e
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.2]) (by linarith [hh.1]))
  · exact a.interior_deriv ⟨e,hh.2⟩

theorem greenN {φ g : ℝ → ℝ} (cf : Continuous φ) (cg : Continuous g)
    (df : ∀ h, HasDerivAt φ (g h) h) :
    (∫ h in (L-π/2)..L, weight L h*((nDiv L h-7*radialN L h)*φ h+
      angularN L h*g h)) = 0 := by
  have cr : Continuous (radialN L) :=
    (continuous_const.mul (by unfold Y X; fun_prop)).div (normalizer_cont L)
      (fun h => (a.n_pos h).ne')
  have ca : Continuous (angularN L) :=
    (show Continuous (S L) by unfold S; fun_prop).div (normalizer_cont L) (fun h => (a.n_pos h).ne')
  apply angular_ibp (by linarith [a.angle.1,pi_pos]) a.patch.hl cr.continuousOn ca.continuousOn
    a.nDiv_cont.integrableOn_Icc _ cf cg df
  intro h hh _
  exact a.angularN_deriv (Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.2]) (by linarith [hh.1]))

#print axioms greenB
#print axioms greenN
