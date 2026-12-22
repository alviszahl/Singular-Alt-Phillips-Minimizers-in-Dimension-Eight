import ForwardBounds
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open RealAnalysis Barrier Rational

structure Selected (s : Sizes) (γ L : ℝ) (f v : ℝ → ℝ → ℝ) : Prop where
  ready : Ready s
  small : Small s γ
  enlarged : Small s.enlarge γ
  data : Profiles s γ f v
  angle : L ∈ Icc (π/4) s.upper
  zero : endpoint s γ f v L = 0
  sign : drift L ≤ 0
  rate : L-π/4 ≤ s.R0*eps γ

theorem selected_exists : ∃ s : Sizes, ∀ᶠ γ in 𝓝[>] (-2:ℝ), ∃ L f v, Selected s γ L f v := by
  obtain ⟨s,r,h⟩ := stress_roots
  refine ⟨s,?_⟩
  filter_upwards [h,eventually_small s,eventually_small s.enlarge] with γ a w e
  obtain ⟨f,v,L,p,_,hl,hz,hs,hr⟩ := a
  exact ⟨L,f,v,r,w,e,p,hl,hz,hs,hr⟩

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem patch : Patch γ L (f L) (v L) := patch_of a.ready a.small a.data a.angle
theorem family : Family s γ f v := profiles_family a.small a.data
theorem larger : Family s.enlarge γ f v :=
  profiles_family a.enlarged (enlarge_profiles a.ready a.small a.data)
theorem calibration_params : Params (beta γ) (m γ) (cos (2*L)) (amp γ L)
    (Mbound s.enlarge.K s.enlarge.K (amp γ L)) s.enlarge.κ := by
  apply params a.enlarged a.angle a.sign
  have k : s.K ≤ s.enlarge.K := le_max_of_le_left (by linarith [s.hk])
  have inc : s.R0 ≤ s.enlarge.R0 := by
    unfold Sizes.R0 Window.rate
    change _ ≤ (s.enlarge.K+2*(s.enlarge.K*s.enlarge.K)*s.η)/(24*(s.c*s.η))
    have hk : 0 ≤ s.K := by linarith [s.hk]
    have he := s.heta
    have hc := s.hc
    have hk' := hk.trans k
    gcongr
  exact a.rate.trans (mul_le_mul_of_nonneg_right inc (exponents a.small).2.2.2.2.2.1.le)

theorem forward {h : ℝ} (hh : h ∈ Ioc 0 L) :
    Forward s.enlarge γ L (f L) (v L) (Z (beta γ) γ (f L) h)
      (V γ (f L) (v L) h) (sin (2*L)) :=
  forward_estimate a.ready a.small a.data a.angle a.sign a.rate hh

theorem jet {h : ℝ} (hh : h ∈ Ioc 0 L)
    (near : Jerr s.enlarge.K * Z (beta γ) γ (f L) h ^ 2 < 1) :
    let z := Z (beta γ) γ (f L) h
    let j := V γ (f L) (v L) h
    |j^2-1+2*amp γ L*sin (2*L)*z| ≤ Jerr s.enlarge.K*z^2 := by
  intro z j
  have inv := supply a.enlarged a.larger a.angle a.zero _ _ _ (a.forward hh)
  rcases inv with bulk|⟨hz,hb,hc,F,Q,A,U,eq,ode,lim,coef,spd⟩
  · exact False.elim (near.not_ge bulk)
  have b := a.patch.expo
  have zp : 0 < z := mul_pos (by linarith [b.1]) (Real.rpow_pos_of_pos
    (a.family.pos L a.angle h hh) _)
  have q := Volterra.jet (s:=2*beta γ-2) zp hz (by linarith [b.1]) (by linarith [b.2.1])
    s.enlarge.hk hb hc ode lim coef spd
  rw [eq] at q
  unfold Jerr
  rw [show 2*amp γ L*sin (2*L)*z = -(4*(-(amp γ L*sin (2*L))/2)*z) by ring,← sub_eq_add_neg]
  exact q

#print axioms selected_exists
#print axioms jet
