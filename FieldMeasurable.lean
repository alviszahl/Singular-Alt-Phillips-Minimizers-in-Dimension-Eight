import EuclideanAxes
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Cone.Window
open Cal

theorem radial_meas : Measurable radial := measurable_norm.inv.smul measurable_id

theorem angle_meas : Measurable (angle blocks) :=
  continuous_arctan.measurable.comp
    (blocks.continuous.snd.norm.measurable.div blocks.continuous.fst.norm.measurable)

theorem angular_meas : Measurable angular := by
  have h := blocks.continuous
  exact blocks.symm.continuous.measurable.comp
    (((continuous_sin.measurable.comp angle_meas).smul
      (h.fst.norm.measurable.inv.smul h.fst.measurable)).prodMk
      ((continuous_cos.measurable.comp angle_meas).neg.smul
        (h.snd.norm.measurable.inv.smul h.snd.measurable)))

theorem distance_meas (L : ℝ) : Measurable (distanceAngle L) :=
  measurable_const.sub angle_meas

theorem distance_range (L : ℝ) (x : E8) : distanceAngle L x ∈ angles L :=
  ⟨sub_le_sub_left (arctan_lt_pi_div_two _).le _,sub_le_self _
    (arctan_nonneg.mpr (div_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

theorem measurable_range {L : ℝ} {g : ℝ → ℝ} (cg : ContinuousOn g (angles L)) :
    Measurable (fun x => g (distanceAngle L x)) := by
  classical
  have c := ContinuousOn.measurable_piecewise cg
    (continuous_const (y:=(0:ℝ))).continuousOn (show MeasurableSet (angles L) from measurableSet_Icc)
  convert c.comp (distance_meas L) using 1
  funext x
  simp [Function.comp,piecewise,distance_range L x]

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem normal_meas : Measurable (normalField L) ∧ Measurable (normalSource L) := by
  have cr : Continuous (radialN L) :=
    (continuous_const.mul (by unfold Y X; fun_prop)).div (normalizer_cont L)
      (fun h => (a.n_pos h).ne')
  have ca : Continuous (angularN L) :=
    (show Continuous (S L) by unfold S; fun_prop).div (normalizer_cont L) (fun h => (a.n_pos h).ne')
  exact ⟨((cr.measurable.comp (distance_meas L)).smul radial_meas).add
    ((ca.measurable.comp (distance_meas L)).smul angular_meas),
    (a.nDiv_cont.measurable.comp (distance_meas L)).div measurable_norm⟩

theorem correction_meas : Measurable (correctionField γ L (f L) (v L)) :=
  measurable_norm.inv.smul (((measurable_range a.fields_cont.1).smul radial_meas).add
    ((measurable_range a.fields_cont.2).smul angular_meas))

omit a in
theorem profile_meas {g : ℝ → ℝ} (cg : ContinuousOn g (Ioc 0 L)) :
    Measurable (fun x => if 0 < distanceAngle L x then g (distanceAngle L x) else 0) := by
  classical
  have c := ContinuousOn.measurable_piecewise cg (continuous_const (y:=(0:ℝ))).continuousOn
    measurableSet_Ioc
  convert c.comp (distance_meas L) using 1
  funext x
  simp [Function.comp,piecewise,(distance_range L x).2]

theorem gradient_meas : Measurable (gradientField γ L (f L) (v L)) := by
  have mf := profile_meas (a.values_cont.1.mono Ioc_subset_Icc_self)
  have mv := profile_meas a.values_cont.2
  have c := (measurable_norm.pow_const (beta γ-1)).smul
    (((measurable_const (a:=beta γ) |>.mul mf).smul radial_meas).add (mv.smul angular_meas))
  convert c using 1
  funext x
  by_cases h : 0 < distanceAngle L x <;> simp [gradientField,combine,h]

theorem source_meas : Measurable (correctionSource γ L (f L) (v L)) := by
  have ca : ContinuousOn (sqD γ L (f L) (v L)) (angles L) :=
    (a.fields_cont.1.pow 2).add (a.fields_cont.2.pow 2)
  have cr : Continuous (radialN L) :=
    (continuous_const.mul (by unfold Y X; fun_prop)).div (normalizer_cont L)
      (fun h => (a.n_pos h).ne')
  have ct : Continuous (angularN L) :=
    (show Continuous (S L) by unfold S; fun_prop).div (normalizer_cont L) (fun h => (a.n_pos h).ne')
  have cb : ContinuousOn (dotD γ L (f L) (v L)) (angles L) :=
    (cr.continuousOn.mul a.fields_cont.1).add (ct.continuousOn.mul a.fields_cont.2)
  have cz : ContinuousOn (Z (beta γ) γ (f L)) (Ioc 0 L) :=
    continuousOn_const.mul ((a.values_cont.1.mono Ioc_subset_Icc_self).rpow_const
      fun h hh => .inl (a.family.pos L a.angle h hh).ne')
  have sub : Ioc 0 L ⊆ angles L := fun _ h => ⟨by linarith [a.patch.hl,h.1],h.2⟩
  have c := profile_meas (((a.nDiv_cont.continuousOn.add
    ((continuousOn_const (c:=eps γ)).mul (cb.mono sub))).neg.div cz (fun _ h => (a.z_pos h).ne')).sub
    ((continuousOn_const (c:=beta γ)).mul (ca.mono sub)))
  have co : Measurable (fun h => -15+8*X L h*extV γ L h-2*(1-X L h^2)*extV γ L h^2) := by
    unfold extV Y X; fun_prop
  have m := @Measurable.ite E8 ℝ _ _ _ _ (fun x => 0 < distanceAngle L x) (fun _ => inferInstance) (measurableSet_lt (measurable_const (a:=(0:ℝ))) (distance_meas L)) c (co.comp (distance_meas L))
  convert m.div (measurable_norm.pow_const (2:ℕ)) using 1
  funext x
  by_cases h : 0 < distanceAngle L x <;> simp [correctionSource,bDiv,h]

#print axioms source_meas
#print axioms gradient_meas

theorem normal_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : E8 ∂volume,
      ‖normalField L x‖ * ‖x‖^(0:ℕ) ≤ C ∧ |normalSource L x| * ‖x‖^(0+1:ℕ) ≤ C := by
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (a.nDiv_cont.continuousOn (s:=angles L))
  refine ⟨max 1 B,lt_max_of_lt_left zero_lt_one,?_⟩
  filter_upwards [regular_ae,a.calibration_ae] with x hx hc
  simp only [pow_zero,mul_one,hc.unit,zero_add,pow_one,normalSource,abs_div,
    abs_of_nonneg (norm_nonneg _),div_mul_cancel₀ _ hx.positive.ne']
  exact ⟨le_max_left _ _,le_max_of_le_right (b _ (distance_range L x))⟩

theorem correction_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : E8 ∂volume,
      ‖correctionField γ L (f L) (v L) x‖ * ‖x‖^(1:ℕ) ≤ C ∧
      |correctionSource γ L (f L) (v L) x| * ‖x‖^(1+1:ℕ) ≤ C := by
  obtain ⟨A,pA,ha⟩ := a.fields_bounded
  obtain ⟨B,_,hb⟩ := a.bDiv_bound
  refine ⟨max A B,lt_max_of_lt_left pA,?_⟩
  filter_upwards [regular_ae] with x hx
  have p := hx.positive
  have q := distance_range L x
  constructor
  · apply le_max_of_le_left
    rw [correctionField,pow_one,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg p.le,mul_comm,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,hx.angular_unit,show ‖radial x‖ = 1 from hx.axes.nr,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one]
    exact ha _ q
  · rw [correctionSource,abs_div,abs_of_nonneg (sq_nonneg ‖x‖),
      div_mul_cancel₀ _ (sq_pos_of_pos p).ne']
    exact le_max_of_le_right (hb _ q)

#print axioms normal_bound
#print axioms correction_bound
