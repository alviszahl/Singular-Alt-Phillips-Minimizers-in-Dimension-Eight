import Central
import Window
import Stress
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Cone.Window
open RealAnalysis

def lam (γ : ℝ) := beta γ*(beta γ+6)
def power (γ : ℝ) := 1-γ/2
def anchor (s : Sizes) (γ : ℝ) (f v : ℝ → ℝ → ℝ) (L : ℝ) :=
  Stress.H (f L) (v L) γ (lam γ) s.η
def sqSlope (v : ℝ → ℝ → ℝ) (L h : ℝ) := v L h ^ 2
def endpoint (s : Sizes) (γ : ℝ) (f v : ℝ → ℝ → ℝ) :=
  stressValue s.η (anchor s γ f v) (sqSlope v)

/-- f(L,h) is in inward distance, v is its h derivative. -/
structure Family (s : Sizes) (γ : ℝ) (f v : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 L, 0 < f L h
  zero : ∀ L ∈ Icc (π/4) s.upper, f L 0 = 0
  cont : ∀ L ∈ Icc (π/4) s.upper, ContinuousOn (f L) (Icc 0 s.η)
  inc : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η, 0 < v L h
  df : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η, HasDerivAt (f L) (v L h) h
  dv : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η, HasDerivAt (v L)
    (drift (L-h)*v L h-lam γ*f L h+γ/2*(f L h)^(γ-1)) h
  anchorCont : ContinuousOn (anchor s γ f v) (Icc (π/4) s.upper)
  anchorBound : ∀ L ∈ Icc (π/4) s.upper, |anchor s γ f v L| ≤ s.K
  slopeCont : ∀ h ∈ Ioc 0 s.η, ContinuousOn (fun L => sqSlope v L h) (Icc (π/4) s.upper)
  slopeBound : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η,
    s.c*h^(eps γ-1) ≤ sqSlope v L h ∧ sqSlope v L h ≤ s.K*h^(eps γ-1)
  driftBound : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η,
    |drift (L-h)| ≤ s.K ∧ |drift (L-h)-drift L| ≤ s.K*h
  classical : ∀ L ∈ Icc (π/4) s.upper, Barrier.Solves L (beta γ) γ
    (fun t => f L (L-t)) (fun t => -v L (L-t))

variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ}

theorem stress_limit (w : Small s γ) (a : Family s γ f v) (hL : L ∈ Icc (π/4) s.upper) :
    Tendsto (Stress.H (f L) (v L) γ (lam γ)) (𝓝[>] 0) (𝓝 (endpoint s γ f v L)) := by
  have sub : Ioc 0 s.η ⊆ Ioc 0 L := Ioc_subset_Ioc le_rfl (s.axis.le.trans hL.1)
  apply Stress.endpoint (a:=fun h => drift (L-h)) s.heta (fun h hh => a.pos L hL h (sub hh))
    (a.df L hL) (a.dv L hL)
  have e := (exponents w).2.2.2.2.2.1
  have hi : IntervalIntegrable (fun h : ℝ => h^(eps γ-1)) volume 0 s.η :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have ca : ContinuousOn (fun h => drift (L-h)*(v L h)^2) (Ioc 0 s.η) := by
    intro h hh
    have r : L-h ∈ Ioo 0 (π/2) := ⟨by linarith [hh.2,s.axis,hL.1],
      by linarith [hh.1,hL.2,s.endangle]⟩
    exact (((drift_deriv r).continuousAt.comp (continuousAt_const.sub continuousAt_id)).mul
      ((a.dv L hL h hh).continuousAt.pow 2)).continuousWithinAt
  apply (hi.1.const_mul (s.K*s.K)).mono' (ca.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (v L h)),mul_assoc s.K s.K]
  exact mul_le_mul (a.driftBound L hL h hh).1 (a.slopeBound L hL h hh).2
    (sq_nonneg _) (by linarith [s.hk])

theorem choose (w : Small s γ) (a : Family s γ f v) :
    ∃ L ∈ Icc (π/4) s.upper, endpoint s γ f v L = 0 ∧
      drift L ≤ 0 ∧ L-π/4 ≤ s.R0*eps γ := by
  let l := π/4
  have hl : l ∈ Icc (π/4) s.upper := left_mem_Icc.mpr s.right.le
  have hp : 0 < power γ := by unfold power; linarith [w.high]
  have p0 : beta γ * power γ = 1 := by
    have hd : 0 < 2-γ := by linarith [w.high]
    unfold beta power
    field_simp
  have hc : 0 < 24*(s.c*s.η) := mul_pos (by norm_num) (mul_pos s.hc s.heta)
  have eq : 24*(s.c*s.η)*s.R0 = s.K+2*(s.K*s.K)*s.η :=
    mul_div_cancel₀ _ hc.ne'
  have small : (s.K+2*(s.K*s.K)*s.η)*eps γ < 24*(s.c*s.η)*(s.upper-π/4) := by
    rw [← eq,mul_assoc]; exact mul_lt_mul_of_pos_left w.angle hc
  let z := fun t => beta γ * (f l t)^power γ
  let D := fun t => v l t * (f l t)^(-γ/2)
  let F := fun t => Stress.H (f l) (v l) γ (lam γ) t - lam γ*(f l t)^2
  have lim : Tendsto F (𝓝[>] 0) (𝓝 (endpoint s γ f v l)) := by
    have ft : Tendsto (f l) (𝓝[>] 0) (𝓝 0) := by
      have f0 := a.cont l hl 0 (left_mem_Icc.mpr s.heta.le)
      unfold ContinuousWithinAt at f0
      rw [a.zero l hl] at f0
      exact f0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT s.heta))
    have k := (stress_limit w a hl).sub ((ft.pow 2).const_mul (lam γ))
    simpa using k
  have cs : ContinuousOn z (Icc 0 s.η) :=
    continuousOn_const.mul ((Real.continuous_rpow_const hp.le).comp_continuousOn (a.cont l hl))
  have ode : ∀ h ∈ Ioo 0 s.η, HasDerivAt z (D h) h ∧ 0 < D h ∧
      D h ^ 2 - 1 = F h * (f l h)^(-γ) ∧ 0 < (f l h)^(-γ) := by
    intro h hh
    have h1 : h ∈ Ioc 0 s.η := ⟨hh.1,hh.2.le⟩
    have h2 := a.pos l hl h ⟨hh.1,hh.2.le.trans s.axis.le⟩
    refine ⟨?_,mul_pos (a.inc l hl h h1) (Real.rpow_pos_of_pos h2 _),?_,Real.rpow_pos_of_pos h2 _⟩
    · have d := ((a.df l hl h h1).rpow_const (p:=power γ) (.inl h2.ne')).const_mul (beta γ)
      rw [show power γ-1= -γ/2 by unfold power; ring] at d
      convert d using 1
      unfold D
      linear_combination -(v l h * (f l h)^(-γ/2))*p0
    · unfold D F Stress.H
      rw [mul_pow,sq ((f l h)^(-γ/2)),← Real.rpow_add h2,add_halves]
      have one : (f l h)^γ * (f l h)^(-γ)=1 := by
        rw [← Real.rpow_add h2,add_neg_cancel,Real.rpow_zero]
      linarith only [one]
  have ms : ∀ L ∈ Icc (π/4) s.upper,
      AEStronglyMeasurable (sqSlope v L) (volume.restrict (Ioc 0 s.η)) := by
    intro L hL
    have c : ContinuousOn (sqSlope v L) (Ioc 0 s.η) :=
      fun h hh => ((a.dv L hL h hh).continuousAt.pow 2).continuousWithinAt
    exact c.aestronglyMeasurable measurableSet_Ioc
  obtain ⟨_,_,_,_,_,he,he'⟩ := exponents w
  have kn : 0 ≤ s.K := by linarith [s.hk]
  have zz : z 0 = 0 := by simp [z,a.zero l hl,Real.zero_rpow hp.ne']
  have central : ∀ h ∈ Ioc 0 s.η, beta γ*(f (π/4) h)^power γ ≤ h := by
    intro h hh
    have h1 := Barrier.central (exponents w).1 (exponents w).2.1
      (by linarith [w.high] : γ < 0) p0 (a.classical l hl)
      (h:=h) ⟨hh.1,hh.2.trans_lt s.axis⟩
    simpa only [l,sub_sub_cancel] using h1
  obtain ⟨L,hL,e,d,r⟩ := select_profile (w:=fun h => (f l h)^(-γ))
    s.endangle s.right s.heta s.unit s.axis he he'.1 s.hc kn kn small
    a.anchorCont a.anchorBound a.slopeCont ms a.slopeBound a.driftBound zz cs central ode lim
  refine ⟨L,hL,e,d,?_⟩
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← mul_assoc _ s.R0,eq]
  exact r
end Cone.Window
#print axioms Cone.Window.choose
