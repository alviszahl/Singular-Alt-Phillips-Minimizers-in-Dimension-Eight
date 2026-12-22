import Result
import Continuity
import Secant
open Real Set MeasureTheory Filter Topology Metric
noncomputable section
namespace Cone.Window
open Cal Rational RealAnalysis
structure Profiles (s : Sizes) (γ : ℝ) (f v : ℝ → ℝ → ℝ) : Prop where
  cosb : -1/20 ≤ cos (2*s.upper)
  coef : ∀ L ∈ Icc (π/4) s.upper, ∀ t ∈ Barrier.arc, Barrier.B (beta γ,L) t ∈ Ioo (1/2) 5
  anchorBound : ∀ L ∈ Icc (π/4) s.upper, |anchor s γ f v L| ≤ s.K
  slopeBound : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η,
    s.c*h^(eps γ-1) ≤ sqSlope v L h ∧ sqSlope v L h ≤ s.K*h^(eps γ-1)
  driftBound : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η,
    |drift (L-h)| ≤ s.K ∧ |drift (L-h)-drift L| ≤ s.K*h
  classical : ∀ L ∈ Icc (π/4) s.upper, Barrier.Solves L (beta γ) γ
    (fun t => f L (L-t)) (fun t => -v L (L-t))


theorem profiles_family {s : Sizes} {γ : ℝ} {f v : ℝ → ℝ → ℝ}
    (w : Small s γ) (p : Profiles s γ f v) : Family s γ f v := by
  have hb : 0 < beta γ := by linarith [(exponents w).1]
  have hg : γ<0 := by linarith [w.high]
  have arc := fun L hL {h : ℝ} => inward (h:=h) (f:=f L) (v:=v L)
    (lt_of_le_of_lt (show L ≤ s.upper from (show L ∈ Icc (π/4) s.upper from hL).2)
       s.endangle) hb hg (p.classical L hL)
  have sub : ∀ L ∈ Icc (π/4) s.upper, Ioc 0 s.η ⊆ Ioo 0 L :=
    fun L hL h hh => ⟨hh.1,hh.2.trans_lt (s.axis.trans_le hL.1)⟩
  have pos : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 L, 0 < f L h := by
    intro L hL h hh
    have a := p.classical L hL
    rcases hh.2.eq_or_lt with eq|lt
    · subst h
      have hl : 0<L := hh.1
      have dec := strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) (L/2))
        (a.1.cont.mono (Icc_subset_Icc le_rfl (by linarith))) (by
          rw [interior_Icc]
          intro x hx
          have t : x ∈ Ioo 0 L := ⟨hx.1,by linarith [hx.2]⟩
          rw [(a.1.diff x t).deriv]
          exact (slopes (hL.2.trans_lt s.endangle) hb hg a t).1)
      have t : 0<L/2 := by linarith
      have cmp := dec (left_mem_Icc.mpr t.le) (right_mem_Icc.mpr t.le) t
      simpa using (a.1.positive (L/2) ⟨t,by linarith⟩).trans cmp
    · exact (arc L hL ⟨hh.1,lt⟩).1
  have valueCont := moving w p.cosb p.coef p.classical (h:=s.η) ⟨s.heta,s.axis⟩
  have slopeCont : ∀ h ∈ Ioc 0 s.η, ContinuousOn (fun L => sqSlope v L h) (Icc (π/4) s.upper) :=
    fun h hh => slope_cont w p.cosb p.coef p.classical ⟨hh.1,hh.2.trans_lt s.axis⟩
  refine ⟨pos,?_,?_,?_,?_,?_,?_,p.anchorBound,slopeCont,p.slopeBound,p.driftBound,p.classical⟩
  · intro L hL
    simpa using (p.classical L hL).2.1
  · intro L hL
    have cm : MapsTo (fun x => L-x) (Icc 0 s.η) (Icc 0 L) :=
      fun x hx => ⟨by linarith [s.axis,hL.1,hx.2],by linarith [hx.1]⟩
    have aux := (p.classical L hL).1.cont.comp (continuousOn_const.sub continuousOn_id) cm
    simpa [Function.comp_def] using aux
  · exact fun L hl h hh => (arc L hl (sub L hl hh)).2.1
  · exact fun L hl h hh => (arc L hl (sub L hl hh)).2.2.1
  · exact fun L hl h hh => (arc L hl (sub L hl hh)).2.2.2
  · have pp := valueCont.rpow_const (p:=γ) (fun L hl =>
      Or.inl (pos L hl s.η ⟨s.heta,s.axis.le.trans hl.1⟩).ne')
    exact ((slopeCont _ ⟨s.heta,le_rfl⟩).sub pp).add
      (continuousOn_const.mul (valueCont.pow 2))

def Physical (T : Split) (s : Sizes) (γ L : ℝ) (f v : ℝ → ℝ) : Prop :=
  let u := candidate T γ L f
  ∃ (g N B : Vec) (A C : R8), Growth N A 0 ∧ Growth B C 1 ∧
    (∀ p r, 0 < r → Finite (ball p r) γ u g) ∧
    (∀ᵐ q ∂(volume : Measure E8), ∃ n : ℝ,
      Link (Forward s γ L f v) (beta γ) (m γ) (cos (2*L)) (amp γ L) s.K ‖q‖
        (cos (2*angle T q)) n (A q) (C q) (u q) (N q) (B q) (g q))

/-- No existence of a root is required from the family. -/
def Data (T : Split) (s : Sizes) (γ : ℝ) : Prop :=
  ∃ f v, Profiles s γ f v ∧
    ∀ L ∈ Icc (π/4) s.upper, endpoint s γ f v L = 0 →
      L-π/4 ≤ s.R0*eps γ → Physical T s γ L (f L) (v L)


theorem realize {T : Split} {s : Sizes} {γ : ℝ}
    (w : Small s γ) (a : Data T s γ) : Available T s γ := by
  obtain ⟨f,v,p,d⟩ := a
  refine ⟨f,v,profiles_family w p,?_⟩
  intro L hl hz hr
  have arc := p.classical L hl
  exact ⟨lift_continuous T (by linarith [hl.1,pi_pos]) (hl.2.trans_lt s.endangle)
    (by linarith [(exponents w).1]) arc.1.cont arc.2.1, d L hl hz hr⟩

theorem improved {T : Split} {s : Sizes} (facts : SobolevOnBalls)
    (inputs : ∀ᶠ γ in 𝓝[>] (-2:ℝ), Data T s γ) :
    ∃ δ R κ : ℝ, 0 < δ ∧ 0 < R ∧ 0 < κ ∧
      ∀ γ ∈ Ioo (-2:ℝ) (-2+δ), SingularMinimum T γ R κ := by
  apply near_minus_two (s:=s) facts
  filter_upwards [eventually_small s,inputs] with γ w i using realize w i
end Cone.Window
#print axioms Cone.Window.improved
