import Endpoint
open Real Set Filter Topology MeasureTheory
namespace Cone.RealAnalysis

theorem center_barrier (β x : ℝ) (hb : 0 < β) :
    4*β*(1-β) ≤ 4*β*(1-β)*(1-x^2)+16*β*x^2-β*(β+6)*x^2 := by
  nlinarith [mul_nonneg hb.le (sq_nonneg x), sq_nonneg (β*x)]

/-- z ≤ id at the central angle. F = H - λ f², w = f^(-γ). -/
theorem center_sign {z D F w : ℝ → ℝ} {E r : ℝ} (hr : 0 < r)
    (zero : z 0 = 0) (cont : ContinuousOn z (Icc 0 r))
    (upper : ∀ h ∈ Ioc 0 r, z h ≤ h)
    (ode : ∀ h ∈ Ioo 0 r, HasDerivAt z (D h) h ∧ 0 < D h ∧
      D h ^ 2 - 1 = F h * w h ∧ 0 < w h)
    (lim : Tendsto F (𝓝[>] 0) (𝓝 E)) : E ≤ 0 := by
  by_contra! he
  obtain ⟨δ,hd,hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (lim.eventually (lt_mem_nhds he))
  let y := min δ r
  have hy : 0 < y := lt_min hd hr
  have hyr : y ≤ r := min_le_right _ _
  have sub : Ioo 0 y ⊆ Ioo 0 r := Ioo_subset_Ioo le_rfl hyr
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope z D hy
    (cont.mono (Icc_subset_Icc le_rfl hyr)) (fun t ht => (ode t (sub ht)).1)
  have hp : 0 < F t := hδ (show t ∈ Ioo 0 δ from
    ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)
  obtain ⟨_,hD,hF,hw⟩ := ode t (sub ht)
  rw [zero,sub_zero,sub_zero,eq_div_iff hy.ne'] at eq
  have hle : D t ≤ 1 := (mul_le_mul_iff_left₀ hy).mp (by
    rw [eq,one_mul]; exact upper y ⟨hy,hyr⟩)
  nlinarith [mul_pos hp hw]

theorem right_angle {b η ε c B : ℝ} {G : ℝ → ℝ → ℝ} {E : ℝ → ℝ}
    (hb : b < π/2) (hb' : π/4 < b)
    (hη : 0 < η) (uη : η ≤ 1) (he : 0 < ε) (ue : ε ≤ 1) (hc : 0 < c)
    (small : B*ε < 24*(c*η)*(b-π/4))
    (center : E (π/4) ≤ 0) (cont : ContinuousOn E (Icc (π/4) b))
    (gi : ∀ L ∈ Icc (π/4) b, IntegrableOn (G L) (Ioc 0 η))
    (low : ∀ L ∈ Icc (π/4) b, ∀ h ∈ Ioc 0 η, c*h^(ε-1) ≤ G L h)
    (err : ∀ L ∈ Icc (π/4) b, |E L+2*drift L*(∫ h in Ioc 0 η, G L h)| ≤ B) :
    ∃ L ∈ Icc (π/4) b, E L = 0 ∧ drift L ≤ 0 ∧ 24*(c*η)*(L-π/4) ≤ B*ε := by
  have bound : ∀ L ∈ Icc (π/4) b, drift L ≤ 0 ∧
      24*(c*η)*(L-π/4) ≤ (B+E L)*ε := by
    intro L h
    have d : 12*(L-π/4) ≤ -drift L := by
      rcases h.1.eq_or_lt with e | e
      · rw [← e,drift_zero]; linarith
      have d := drift_slope (by positivity) (h.2.trans_lt hb) e
      rw [drift_zero] at d
      linarith
    have hn : 0 ≤ -drift L := by linarith [h.1]
    have p := mul_le_mul d (mass hη uη he ue hc (gi L h) (low L h)) (mul_pos hc hη).le hn
    have q := mul_le_mul_of_nonneg_right (abs_le.mp (err L h)).1 he.le
    constructor <;> linarith
  have pos : 0 ≤ E b := by
    by_contra! hn
    linarith [(bound b (right_mem_Icc.mpr hb'.le)).2,mul_neg_of_neg_of_pos hn he]
  obtain ⟨L,hL,hz⟩ := intermediate_value_Icc hb'.le cont
    (show (0:ℝ) ∈ Icc (E (π/4)) (E b) from ⟨center,pos⟩)
  exact ⟨L,hL,hz,(bound L hL).1,by simpa [hz] using (bound L hL).2⟩
end Cone.RealAnalysis
#print axioms Cone.RealAnalysis.center_barrier
#print axioms Cone.RealAnalysis.center_sign
#print axioms Cone.RealAnalysis.right_angle
