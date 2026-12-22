import Directional
open Real Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Window
open Cal

theorem finite_ftc {s : Set ℝ} (hs : s.Finite) {F D : ℝ → ℝ} (c : Continuous F)
    {a b : ℝ} (ab : a ≤ b) (i : IntervalIntegrable D volume a b)
    (d : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt F (D t) t) :
    (∫ t in a..b, D t) = F b-F a := by
  induction s, hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab c.continuousOn
      (fun t ht => d t ht (notMem_empty _)) i
  | @insert x s _ _ ih =>
    by_cases h : x ∈ Ioo a b
    · have j := i.mono_set (c:=a) (d:=x) (by
        rw [uIcc_of_le h.1.le,uIcc_of_le ab]; exact Icc_subset_Icc_right h.2.le)
      have k := i.mono_set (c:=x) (d:=b) (by
        rw [uIcc_of_le h.2.le,uIcc_of_le ab]; exact Icc_subset_Icc_left h.1.le)
      have l := ih h.1.le j (fun t ht n => d t ⟨ht.1,ht.2.trans h.2⟩
        (by simp [ht.2.ne,n]))
      have r := ih h.2.le k (fun t ht n => d t ⟨h.1.trans ht.1,ht.2⟩
        (by simp [ht.1.ne',n]))
      rw [← intervalIntegral.integral_add_adjacent_intervals j k,l,r]
      ring
    · exact ih ab i fun t ht n => d t ht (by
        have e : t ≠ x := fun eq => h (eq ▸ ht)
        simp [e,n])

theorem finite_quad (A B C : ℝ) (n : C ≠ 0) :
    {t : ℝ | A*t^2+B*t+C=0}.Finite := by
  by_cases h : ∃ t, A*t^2+B*t+C=0
  · obtain ⟨x,hx⟩ := h
    by_cases a : A=0
    · subst A
      have b : B ≠ 0 := by intro e; apply n; simpa [e] using hx
      apply (finite_singleton x).subset
      intro t ht
      change (0:ℝ)*t^2+B*t+C=0 at ht
      exact mul_left_cancel₀ b (by linarith)
    · apply (Set.finite_singleton (-B/A-x) |>.insert x).subset
      intro t ht
      change A*t^2+B*t+C=0 at ht
      have k : (t-x)*(A*(t+x)+B) = 0 := by linarith
      rcases mul_eq_zero.mp k with e|e
      · exact Or.inl (sub_eq_zero.mp e)
      · right
        change t = -B/A-x
        rw [eq_sub_iff_add_eq,eq_div_iff a]
        linarith
  · simp only [not_exists] at h
    simp [h]

def rayLine (x w : E8) (t : ℝ) := x+t • w

theorem block_quad (x w : Four) (t : ℝ) :
    ‖x+t • w‖^2 = ‖w‖^2*t^2+2*⟪x,w⟫*t+‖x‖^2 := by
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
  ring

theorem coord_interface {L : ℝ} {x : E8} (hx : regular x) (e : distanceAngle L x = 0) :
    ‖(blocks x).2‖^2 - (tan L)^2*‖(blocks x).1‖^2 = 0 := by
  have h : L = angle blocks x := sub_eq_zero.mp e
  rw [h,angle,tan_arctan]
  have := norm_pos_iff.mpr hx.1
  field_simp
  ring

theorem interface_ae (L : ℝ) :
    ∀ᵐ x : E8 ∂volume, ‖(blocks x).2‖^2 - (tan L)^2*‖(blocks x).1‖^2 ≠ 0 := by
  have m : MeasurableSet {x : E8 | ¬ ‖(blocks x).2‖^2 - (tan L)^2*‖(blocks x).1‖^2 ≠ 0} := by
    simp only [not_not]
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  rw [ae_iff,← join_volume.measure_preimage m.nullMeasurableSet,Measure.volume_eq_prod,
    Measure.prod_apply (join_volume.measurable m)]
  rw [← lintegral_zero (μ:=(volume : Measure Four))]
  apply lintegral_congr
  intro x
  have t : (Prod.mk x ⁻¹' (blocks.symm ⁻¹'
      {x : E8 | ¬ ‖(blocks x).2‖^2 - (tan L)^2*‖(blocks x).1‖^2 ≠ 0})) ⊆
      Metric.sphere (0:Four) (|tan L| * ‖x‖) := by
    intro y hy
    simp only [mem_preimage,mem_setOf_eq,blocks.apply_symm_apply,not_not] at hy
    rw [Metric.mem_sphere,dist_zero_right]
    have h : ‖y‖^2 = (|tan L| *‖x‖)^2 := by rw [mul_pow,sq_abs]; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h
  exact measure_mono_null t (Measure.addHaar_sphere volume _ _)

theorem line_exceptions (w : E8) (L : ℝ) : ∀ᵐ x : E8 ∂volume,
    ∃ s : Set ℝ, s.Finite ∧ ∀ t ∉ s, regular (rayLine x w t) ∧ distanceAngle L (rayLine x w t) ≠ 0 := by
  filter_upwards [regular_ae,interface_ae L] with x hx hi
  have fst := finite_quad (‖(blocks w).1‖^2) (2*⟪(blocks x).1,(blocks w).1⟫)
    (‖(blocks x).1‖^2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx.1))
  have snd := finite_quad (‖(blocks w).2‖^2) (2*⟪(blocks x).2,(blocks w).2⟫)
    (‖(blocks x).2‖^2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx.2))
  have cut := finite_quad (‖(blocks w).2‖^2-(tan L)^2*‖(blocks w).1‖^2)
    (2*⟪(blocks x).2,(blocks w).2⟫-(tan L)^2*(2*⟪(blocks x).1,(blocks w).1⟫)) _ hi
  refine ⟨_,(fst.union snd).union cut,?_⟩
  intro t ht
  simp only [mem_union,mem_setOf_eq,not_or] at ht
  have h : regular (rayLine x w t) := by
    simp only [regular,rayLine,map_add,map_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    constructor
    · intro e
      apply ht.1.1
      rw [← block_quad,e,norm_zero]; norm_num
    · intro e
      apply ht.1.2
      rw [← block_quad,e,norm_zero]; norm_num
  refine ⟨h,fun e => ht.2 ?_⟩
  have z := coord_interface h e
  simp only [rayLine,map_add,map_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    block_quad] at z
  linarith only [z]

#print axioms line_exceptions


