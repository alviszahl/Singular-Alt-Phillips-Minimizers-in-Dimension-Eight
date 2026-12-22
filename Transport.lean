import TRPullback
import FatouMotion
import TRPotential
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Window
open Cal

theorem transport {p : E8} {r γ : ℝ} (hr : 0 < r) {u : R8} {g X : Vec}
    (hardy : ∀ u g, H1 (ball p r) u g → MemLp (fun y => u y / ‖y‖) 2 (vol (ball p r)))
    (f : Cal.Finite (ball p r) γ u g) (h : testField (ball p r) X)
    (along : ∀ᵐ x ∂vol (ball p r), ∀ (c : ℝ → E8) (v : E8), c 0 = x →
      HasDerivAt c v 0 → HasDerivAt (u ∘ c) ⟪g x,v⟫ 0)
    (pos : ∀ x, 0 ≤ u x) :
    let U := ball p r
    ∃ E : ℝ → ℝ, E 0 = energy U γ u g ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∃ d, Cal.Finite U γ (moved u X t) d ∧
        E t = energy U γ (moved u X t) d ∧ SameTrace U u (moved u X t) g d) ∧
      HasDerivAt E (deriv E 0) 0 ∧ HasDerivAt (deriv E) (deriv (deriv E) 0) 0 ∧
      Tendsto (fun t => 2*(E t-E 0-deriv E 0*t)/t^2) (𝓝[≠] 0)
        (𝓝 (deriv (deriv E) 0)) ∧
      ∀ b : ℝ, (IntegrableOn (fun x => (⟪g x,X x⟫ / ‖x‖)^2) U → b < velocity U g X) → ∀ᶠ t in 𝓝[≠] (0:ℝ),
        b*t^2 ≤ ∫ y in U, ((moved u X t y-u y)/‖y‖)^2 := by
  obtain ⟨E,an,ae,z⟩ := trEnergy hr f h (trPullback hr f.toH1 h) pos
  obtain ⟨_,_,sm⟩ := affineSmall h
  refine ⟨E,z,ae,an.differentiableAt.hasDerivAt,an.deriv.differentiableAt.hasDerivAt,
    trTaylor an,velocity_bound hardy hr f h along ?_ (sm.mono fun _ q => q.2.2)⟩
  filter_upwards [ae] with t ht
  exact ⟨ht.choose,ht.choose_spec.1⟩

#print axioms transport
