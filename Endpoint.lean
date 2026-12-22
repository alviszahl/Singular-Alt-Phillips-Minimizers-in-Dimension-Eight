import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set MeasureTheory
namespace Cone.RealAnalysis
open Real
noncomputable def drift (x : ℝ) := 6 * cos (2*x) / sin (2*x)

theorem drift_deriv {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) :
    HasDerivAt drift (-12 / sin (2*x)^2) x := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (x:=2*x) (by linarith [hx.1]) (by linarith [hx.2])
  have h : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2:ℝ)
  unfold drift
  convert ((h.cos.const_mul 6).div h.sin hp.ne') using 1
  dsimp
  apply congrArg (fun a : ℝ => a / sin (2*x)^2)
  nlinarith [Real.sin_sq_add_cos_sq (2*x)]

theorem drift_slope {x y : ℝ} (hx : 0 < x) (hy : y < π/2) (h : x < y) :
    12*(y-x) ≤ drift x - drift y := by
  have sub : Icc x y ⊆ Ioo 0 (π/2) := fun _ hz =>
    ⟨hx.trans_le hz.1, lt_of_le_of_lt hz.2 hy⟩
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope drift
    (fun t => -12 / sin (2*t)^2) h
    (fun _ ht => (drift_deriv (sub ht)).continuousAt.continuousWithinAt)
    (fun _ ht => drift_deriv (sub (Ioo_subset_Icc_self ht)))
  have hz' := sub (Ioo_subset_Icc_self hz)
  have hp := Real.sin_pos_of_pos_of_lt_pi (x:=2*z) (by linarith [hz'.1]) (by linarith [hz'.2])
  have hb : -12 / sin (2*z)^2 ≤ -12 := by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).2
    nlinarith [Real.sin_sq_add_cos_sq (2*z), sq_nonneg (cos (2*z))]
  rw [eq] at hb
  linarith [(div_le_iff₀ (sub_pos.mpr h)).1 hb]

theorem mass {η ε c : ℝ} (hη : 0 < η) (uη : η ≤ 1)
    (he : 0 < ε) (ue : ε ≤ 1) (hc : 0 < c)
    {G : ℝ → ℝ} (gi : IntegrableOn G (Ioc 0 η))
    (low : ∀ h ∈ Ioc 0 η, c*h^(ε-1) ≤ G h) :
    c*η ≤ ε * ∫ h in Ioc 0 η, G h := by
  have hi : IntervalIntegrable (fun h : ℝ => h^(ε-1)) volume 0 η :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have cmp := setIntegral_mono_on (hi.1.const_mul c) gi measurableSet_Ioc low
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hη.le,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow he.ne', sub_zero] at cmp
  have aux := mul_le_mul_of_nonneg_left cmp he.le
  have hpow := Real.rpow_le_rpow_of_exponent_ge hη uη ue
  rw [Real.rpow_one] at hpow
  calc
    _ ≤ c*η^ε := mul_le_mul_of_nonneg_left hpow hc.le
    _ = ε*(c*(η^ε/ε)) := by field_simp
    _ ≤ _ := aux
theorem drift_zero : drift (π/4) = 0 := by
  unfold drift
  rw [show 2*(π/4)=π/2 by ring, Real.cos_pi_div_two]
  simp

theorem angle {a b η ε c B : ℝ} {G : ℝ → ℝ → ℝ} {E : ℝ → ℝ}
    (ha : 0 < a) (ha' : a < π/4) (hb : b < π/2) (hb' : π/4 < b)
    (hη : 0 < η) (uη : η ≤ 1) (he : 0 < ε) (ue : ε ≤ 1) (hc : 0 < c)
    (small : B*ε < 24*(c*η)*min (π/4-a) (b-π/4))
    (cont : ContinuousOn E (Icc a b))
    (gi : ∀ L ∈ Icc a b, IntegrableOn (G L) (Ioc 0 η))
    (low : ∀ L ∈ Icc a b, ∀ h ∈ Ioc 0 η, c*h^(ε-1) ≤ G L h)
    (err : ∀ L ∈ Icc a b, |E L+2*drift L*(∫ h in Ioc 0 η, G L h)| ≤ B) :
    ∃ L ∈ Ioo a b, E L = 0 ∧ 24*(c*η)*|L-π/4| ≤ B*ε := by
  have hpos := mul_pos hc hη
  have hx : ∀ L ∈ Icc a b, L < π/4 → 24*(c*η)*(π/4-L) ≤ (B-E L)*ε := by
    intro L h hl
    have d := drift_slope (ha.trans_le h.1) (hb'.trans hb) hl
    rw [drift_zero] at d
    have v := mass hη uη he ue hc (gi L h) (low L h)
    have p := mul_le_mul (show 12*(π/4-L) ≤ drift L by linarith) v hpos.le
      (show 0 ≤ drift L by linarith)
    have q := mul_le_mul_of_nonneg_right (abs_le.mp (err L h)).2 he.le
    linarith
  have hy : ∀ L ∈ Icc a b, π/4 < L → 24*(c*η)*(L-π/4) ≤ (B+E L)*ε := by
    intro L h hl
    have d := drift_slope (ha.trans ha') (lt_of_le_of_lt h.2 hb) hl
    rw [drift_zero] at d
    have v := mass hη uη he ue hc (gi L h) (low L h)
    have p := mul_le_mul (show 12*(L-π/4) ≤ -drift L by linarith) v hpos.le
      (show 0 ≤ -drift L by linarith)
    have q := mul_le_mul_of_nonneg_right (abs_le.mp (err L h)).1 he.le
    linarith
  have hab := (ha'.trans hb').le
  have neg : E a < 0 := by
    have k := hx a (left_mem_Icc.mpr hab) ha'
    have q := mul_le_mul_of_nonneg_left (min_le_left (π/4-a) (b-π/4))
      (show 0 ≤ 24*(c*η) by positivity)
    by_contra! hn
    linarith [mul_nonneg hn he.le]
  have pos : 0 < E b := by
    have k := hy b (right_mem_Icc.mpr hab) hb'
    have q := mul_le_mul_of_nonneg_left (min_le_right (π/4-a) (b-π/4))
      (show 0 ≤ 24*(c*η) by positivity)
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn he.le]
  obtain ⟨L,hL,hz⟩ := intermediate_value_Icc hab cont (show (0:ℝ) ∈ Icc (E a) (E b) from ⟨neg.le,pos.le⟩)
  refine ⟨L, ⟨lt_of_le_of_ne hL.1 ?_,lt_of_le_of_ne hL.2 ?_⟩, hz, ?_⟩
  · intro hh; subst L; linarith
  · intro hh; subst L; linarith
  · rcases lt_trichotomy L (π/4) with h | h | h
    · rw [abs_of_neg (sub_neg.mpr h)]
      have hh := hx L hL h
      rw [hz] at hh
      linarith
    · rw [h,sub_self,abs_zero,mul_zero]
      exact mul_nonneg (le_trans (abs_nonneg _) (err L hL)) he.le
    · rw [abs_of_pos (sub_pos.mpr h)]
      simpa [hz] using hy L hL h
-- The factor h kills the singularity uniformly in the exponent.
theorem error_bound {η ε D C B H a : ℝ} {G A : ℝ → ℝ}
    (hη : 0 < η) (uη : η ≤ 1) (he : 0 < ε) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hh : |H| ≤ B)
    (gi : IntegrableOn G (Ioc 0 η))
    (ai : IntegrableOn (fun h => A h * G h) (Ioc 0 η))
    (upper : ∀ h ∈ Ioc 0 η, |G h| ≤ C*h^(ε-1))
    (lip : ∀ h ∈ Ioc 0 η, |A h-a| ≤ D*h) :
    |(H-2*(∫ h in Ioc 0 η, A h * G h))+2*a*(∫ h in Ioc 0 η, G h)| ≤
      B + 2*(D*C)*η := by
  have si := ai.sub (gi.const_mul a)
  have cmp : |∫ h in Ioc 0 η, A h * G h - a*G h| ≤ η*(D*C) := by
    refine abs_integral_le_integral_abs.trans ?_
    have cp := setIntegral_mono_on si.abs
      (show IntegrableOn (fun _ : ℝ => D*C) (Ioc 0 η) by exact integrableOn_const measure_Ioc_lt_top.ne)
      measurableSet_Ioc (by
        intro h hh'
        change |A h * G h - a * G h| ≤ D*C
        rw [← sub_mul, abs_mul]
        apply (mul_le_mul (lip h hh') (upper h hh') (abs_nonneg _) (mul_nonneg hd hh'.1.le)).trans
        have rp : h^(ε-1)*h = h^ε := by rw [← Real.rpow_add_one hh'.1.ne', sub_add_cancel]
        calc
          _ = D*C*(h^(ε-1)*h) := by ring
          _ ≤ D*C := by
            rw [rp]
            exact mul_le_of_le_one_right (mul_nonneg hd hc)
              (Real.rpow_le_one hh'.1.le (hh'.2.trans uη) he.le))
    simpa [setIntegral_const,Real.volume_real_Ioc,hη.le] using cp
  rw [integral_sub ai (gi.const_mul a), integral_const_mul] at cmp
  rw [abs_le] at hh cmp ⊢
  constructor <;> linarith

theorem endpoint_continuity {η ε C : ℝ} {S : Set ℝ} {F : ℝ → ℝ → ℝ}
    {H : ℝ → ℝ} (he : 0 < ε)
    (meas : ∀ x ∈ S, AEStronglyMeasurable (F x) (volume.restrict (Ioc 0 η)))
    (bound : ∀ x ∈ S, ∀ h ∈ Ioc 0 η, |F x h| ≤ C*h^(ε-1))
    (ch : ContinuousOn H S) (cf : ∀ h ∈ Ioc 0 η, ContinuousOn (fun x => F x h) S) :
    ContinuousOn (fun x => H x - 2*(∫ h in Ioc 0 η, F x h)) S := by
  have hi : IntervalIntegrable (fun h : ℝ => h^(ε-1)) volume 0 η :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hh : IntegrableOn (fun t : ℝ => C*t^(ε-1)) (Ioc 0 η) := hi.1.const_mul C
  have hc := continuousOn_of_dominated meas (fun x hx =>
    (ae_restrict_mem measurableSet_Ioc).mono (fun h h1 => by
      rw [Real.norm_eq_abs]; exact bound x hx h h1)) hh
    ((ae_restrict_mem measurableSet_Ioc).mono cf)
  exact ch.sub (continuousOn_const.mul hc)
end Cone.RealAnalysis
#print axioms Cone.RealAnalysis.error_bound
#print axioms Cone.RealAnalysis.endpoint_continuity
#print axioms Cone.RealAnalysis.angle
