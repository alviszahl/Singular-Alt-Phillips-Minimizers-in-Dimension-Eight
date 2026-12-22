import TransportDefs
open Real Set Filter Topology MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Window
open Cal

theorem fatou_bound {μ : Measure E8} {f : ℕ → R8} {g : R8} {b : ℝ}
    (pos : ∀ n x, 0 ≤ f n x) (i : ∀ n, Integrable (f n) μ)
    (bound : ∀ n, (∫ x, f n x ∂μ) ≤ b) (mg : Measurable g) (pg : ∀ x, 0 ≤ g x)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ b := by
  have hb := (integral_nonneg (pos 0) (μ := μ)).trans (bound 0)
  have key : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal b := by
    have fat := lintegral_liminf_le' (μ := μ) (f := fun n x => ENNReal.ofReal (f n x))
      (fun n => (i n).aemeasurable.ennreal_ofReal)
    apply le_trans _ (le_trans fat _)
    · apply lintegral_mono_ae
      filter_upwards [lim] with x h
      exact (ENNReal.tendsto_ofReal h).liminf_eq.ge
    · refine liminf_le_of_le (h := ?_)
      intro c hc
      obtain ⟨n,hn⟩ := hc.exists
      apply hn.trans
      rw [← ofReal_integral_eq_lintegral_ofReal (i n) (ae_of_all _ (pos n))]
      exact ENNReal.ofReal_le_ofReal (bound n)
  have h : Integrable g μ := by
    refine ⟨mg.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (pg _)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pg) h.aestronglyMeasurable]
  simpa [ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top key

theorem inverse_motion {U : Set E8} {X : Vec} (h : testField U X)
    (bij : ∀ᶠ t in 𝓝 (0:ℝ), Function.Surjective (fun y => y + t • X y)) (x : E8) :
    HasDerivAt (fun t : ℝ => Function.invFun (fun y => y + t • X y) x) (-X x) 0 := by
  let c := fun t : ℝ => Function.invFun (fun y => y + t • X y) x
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), c t - x = -(t • X (c t)) := by
    filter_upwards [bij] with t ht
    have e : c t + t • X (c t) = x := Function.invFun_eq (ht x)
    exact sub_eq_iff_eq_add.mpr (by rw [← e]; abel)
  have z : c 0 = x := by simpa [c] using (Function.invFun_eq (f := fun y => y + (0:ℝ) • X y)
    (b := x) ⟨x,by simp⟩)
  obtain ⟨C,hC⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
  have t : Tendsto c (𝓝 0) (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun a : ℝ => ‖a‖*C) (𝓝 0) (𝓝 0) by
        simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).norm.mul_const C)
    filter_upwards [eq] with a ha
    rw [ha,norm_neg,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ((h.1.continuous.continuousAt.tendsto.comp t).neg.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [eq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha hn
  change -X (c a) = a⁻¹ • (c (0+a)-c 0)
  rw [zero_add,z,ha,smul_neg,inv_smul_smul₀ (show a ≠ 0 from hn)]


theorem velocity_bound {p : E8} {r γ : ℝ} {u : R8} {g X : Vec}
    (hardy : ∀ u g, H1 (ball p r) u g → MemLp (fun y => u y / ‖y‖) 2 (vol (ball p r)))
    (_hr : 0 < r) (f : Cal.Finite (ball p r) γ u g) (h : testField (ball p r) X)
    (along : ∀ᵐ x ∂vol (ball p r), ∀ (c : ℝ → E8) (v : E8), c 0 = x →
      HasDerivAt c v 0 → HasDerivAt (u ∘ c) ⟪g x,v⟫ 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), ∃ d, Cal.Finite (ball p r) γ (moved u X t) d)
    (bij : ∀ᶠ t in 𝓝 (0:ℝ), Function.Surjective (fun y => y + t • X y)) :
    let U := ball p r
    ∀ b : ℝ, (IntegrableOn (fun x => (⟪g x,X x⟫ / ‖x‖)^2) U → b < velocity U g X) →
      ∀ᶠ t in 𝓝[≠] (0:ℝ), b*t^2 ≤ ∫ y in U, ((moved u X t y-u y)/‖y‖)^2 := by
  intro U b hb
  by_contra bad
  obtain ⟨t,lim,ht⟩ := exists_seq_forall_of_frequently
    (((not_eventually.mp bad).and_eventually (hf.filter_mono nhdsWithin_le_nhds)).and_eventually
      self_mem_nhdsWithin)
  let Q : ℕ → R8 := fun n y => ((moved u X (t n) y-u y)/‖y‖)^2/(t n)^2
  have i (n : ℕ) : Integrable (Q n) (vol U) := by
    obtain ⟨d,fd⟩ := (ht n).1.2
    have hi := ((hardy _ _ fd.toH1).sub (hardy _ _ f.toH1)).integrable_sq
    simpa only [Q,Pi.sub_apply,← sub_div] using hi.div_const ((t n)^2)
  have bnd (n : ℕ) : (∫ y in U, Q n y) ≤ b := by
    unfold Q
    rw [integral_div,div_le_iff₀ (sq_pos_of_ne_zero (show t n ≠ 0 from (ht n).2))]
    exact le_of_not_ge (ht n).1.1
  have mg : Measurable (fun x => (⟪g x,X x⟫ / ‖x‖)^2) :=
    (((show Continuous (fun z : E8 × E8 => ⟪z.1,z.2⟫) by fun_prop).measurable.comp (f.grad_meas.prodMk h.1.continuous.measurable)).div measurable_norm).pow_const _
  suffices q : ∀ᵐ x ∂vol U, Tendsto (fun n => Q n x) atTop (𝓝 ((⟪g x,X x⟫ / ‖x‖)^2)) by
    have k := fatou_bound (fun n x => div_nonneg (sq_nonneg _) (sq_nonneg _)) i bnd mg
      (fun _ => sq_nonneg _) q
    exact (hb k.1).not_ge k.2
  filter_upwards [along] with x hx
  let c := fun s : ℝ => Function.invFun (fun y => y + s • X y) x
  have z : c 0 = x := by simpa [c] using (Function.invFun_eq (f := fun y => y + (0:ℝ) • X y)
    (b := x) ⟨x,by simp⟩)
  have d := (hasDerivAt_iff_tendsto_slope_zero.mp (hx c _ z (inverse_motion h bij x))).comp lim
  have k := (d.div_const ‖x‖).pow 2
  simp only [Function.comp_apply,zero_add,z,inner_neg_right,neg_div,neg_sq] at k
  apply k.congr'
  filter_upwards with n
  simp only [Q,moved,Function.comp_apply,smul_eq_mul,c,div_eq_mul_inv,mul_pow,inv_pow]
  ring

#print axioms velocity_bound
