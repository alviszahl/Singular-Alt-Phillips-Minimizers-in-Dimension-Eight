import Improved
import Variation
open Real Set MeasureTheory Filter Topology Metric
noncomputable section
namespace Cone.Window

def Good (b : ℝ) : Prop :=
  -1/20 ≤ cos (2*b) ∧ ∀ᶠ γ in 𝓝[>] (-2:ℝ), ∀ L ∈ Icc (π/4) b,
    ∀ t ∈ Barrier.arc, Barrier.B (beta γ,L) t ∈ Ioo (1/2) 5

theorem good_window : ∀ᶠ b in 𝓝[>] (π/4), Good b := by
  have cp : ContinuousAt (fun z : ℝ × ℝ => (beta z.1,z.2)) (-2,π/4) := by
    unfold beta
    fun_prop (disch := norm_num)
  have ht : Tendsto (fun z : ℝ × ℝ => (beta z.1,z.2)) (𝓝 (-2,π/4)) (𝓝 Barrier.base) := by
    have H := cp.tendsto
    norm_num [Barrier.base,beta] at H ⊢
    exact H
  have nb := ht.eventually (Barrier.uniform (by norm_num : (1:ℝ)/2<1) (by norm_num : (19:ℝ)/4<5))
  obtain ⟨r,hr,sub⟩ := Metric.eventually_nhds_iff.mp nb
  have hc : Continuous (fun t : ℝ => cos (2*t)) := by fun_prop
  have c0 : (-1:ℝ)/20 < cos (2*(π/4)) := by
    rw [show 2*(π/4)=π/2 by ring,cos_pi_div_two]
    norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (lt_mem_nhds c0)),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (π/4) hr)] with b hb bd
  refine ⟨le_of_lt hb,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (-2:ℝ) hr)] with γ hg
  intro L hl
  apply @sub (γ,L)
  simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] at bd hg ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
  exact ⟨hg,by linarith [hl.2,(abs_lt.mp bd).2]⟩
open scoped RealInnerProductSpace
open Coercive RealAnalysis
theorem drift_control {a b η : ℝ} (ha : η < a) (hb : b < π/2)
    :
    ∃ D : ℝ, 0<D ∧ ∀ L ∈ Icc a b, ∀ h ∈ Ioc 0 η,
      |drift (L-h)| ≤ D ∧ |drift (L-h)-drift L| ≤ D*h := by
  let S := Icc (a-η) b
  have hs : ∀ x ∈ S, x ∈ Ioo 0 (π/2) := fun x hx =>
    ⟨lt_of_lt_of_le (sub_pos.mpr ha) hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hc : ContinuousOn drift S := fun x hx =>
    (drift_deriv (hs x hx)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun x => -12 / sin (2*x)^2) S := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have := hs x hx
    exact pow_ne_zero _ (sin_pos_of_pos_of_lt_pi (by linarith [this.1])
      (by linarith [this.2])).ne'
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨1+|A|+|B|,by positivity,?_⟩
  intro L hl h hh
  have sub : Icc (L-h) L ⊆ S := fun _ hx =>
    ⟨by linarith [hx.1,hl.1,hh.2],hx.2.trans hl.2⟩
  have lt : L-h<L := by linarith [hh.1]
  have h1 := hA _ (sub (left_mem_Icc.mpr lt.le))
  rw [Real.norm_eq_abs] at h1
  refine ⟨by linarith [le_abs_self A, abs_nonneg B],?_⟩
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope drift
    (fun t => -12 / sin (2*t)^2) lt (hc.mono sub)
    (fun t ht => drift_deriv (hs _ (sub (Ioo_subset_Icc_self ht))))
  have h2 := hB x (sub (Ioo_subset_Icc_self hx))
  dsimp at h2
  rw [eq,show L-(L-h)=h by ring,abs_div,abs_of_pos hh.1] at h2
  rw [abs_sub_comm]
  exact (div_le_iff₀ hh.1).mp (h2.trans (by linarith [le_abs_self B,abs_nonneg A]))


def WeakProfile (γ L : ℝ) (u : Angular.Pair (Angular.arc L)) : Prop :=
  let lam := lam γ
  u ∈ Angular.space L ∧ Angular.cost γ u.1 ≠ ⊤ ∧
    (∀ᵐ x ∂Angular.arc L, 0 < u.1 x) ∧
    (∀ v ∈ Angular.space L, Angular.cost γ v.1 ≠ ⊤ →
      Angular.J lam γ u + (1/10)*‖u-v‖^2 ≤ Angular.J lam γ v) ∧
    2*Angular.Q lam u = -γ*(Angular.cost γ u.1).toReal ∧
    (∀ v ∈ Angular.space L, 0 ≤ᵐ[Angular.arc L] ⇑v.1 → lam*⟪u.1,v.1⟫ ≤ ⟪u.2,v.2⟫) ∧
    (∀ g r : ℝ → ℝ, MemLp g 2 (Angular.arc L) → MemLp r 2 (Angular.arc L) →
      ContinuousOn (fun x => p x*g x) (Icc 0 L) →
      (∀ x ∈ Ioo 0 L, HasDerivAt (fun t => p t*g t) (p x*r x) x) →
      (∫ x in (0:ℝ)..L, p x*r x*u.1 x) + (∫ x in (0:ℝ)..L, p x*g x*u.2 x) = 0)

theorem weak_window : ∀ᶠ b in 𝓝[>] (π/4), π/4 < b ∧ b < π/2 ∧
    -1/20 ≤ cos (2*b) ∧ ∀ᶠ γ in 𝓝[>] (-2:ℝ), ∀ L ∈ Icc (π/4) b,
      (∀ t ∈ Barrier.arc, Barrier.B (beta γ,L) t ∈ Ioo (1/2) 5) ∧
      ∃! u, WeakProfile γ L u := by
  filter_upwards [good_window, Ioo_mem_nhdsGT (show π/4 < π/2 by linarith [pi_pos]),
    Ioo_mem_nhdsGT (show π/4 < π/4+1/40 by linarith)] with b gb hb wb
  refine ⟨hb.1,hb.2,gb.1,?_⟩
  filter_upwards [gb.2,Ioo_mem_nhdsGT (show (-2:ℝ)< -4/3 by norm_num)] with γ coef hg
  intro L hl
  obtain ⟨u,hu⟩ := Angular.profile_exists hg.1 hg.2 ⟨hl.1,hl.2.trans wb.2.le⟩
  have a : WeakProfile γ L u := hu
  refine ⟨coef L hl,u,a,?_⟩
  intro v hv
  have g1 := a.2.2.2.1 v hv.1 hv.2.1
  have g2 := hv.2.2.2.1 u a.1 a.2.1
  have t : ‖v-u‖=0 := by
    nlinarith [sq_nonneg ‖u-v‖, norm_nonneg (v-u)]
  exact sub_eq_zero.mp (norm_eq_zero.mp t)
end Cone.Window
#print axioms Cone.Window.weak_window
#print axioms Cone.Window.good_window
#print axioms Cone.Window.drift_control
