import WeightedGreen
import PolarGreen
open Real Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Cone.Literature
open Cal Window

/- See REFERENCES.md for the Sobolev results used below. -/

-- H. Extension on a ball followed by the classical whole-space Hardy inequality.
axiom hardy_ball (x : E8) (r : ℝ) (hr : 0 < r) :
  ∀ u g, H1 (ball x r) u g → MemLp (fun y => u y / ‖y‖) 2 (vol (ball x r))

-- T. Zero extension, gluing and the scalar Lipschitz chain rule.
axiom trunc_trace (x : E8) (r : ℝ) (hr : 0 < r) :
  let U := ball x r
  ∀ u v g d, H1 U u g → H1 U v d → SameTrace U u v g d →
    ∀ m δ : ℝ, 0 < m → m ≤ 1 → 0 < δ →
    SameTrace U (trunc m δ ∘ u) (trunc m δ ∘ v)
      (fun y => Cal.slope m δ (u y) • g y) (fun y => Cal.slope m δ (v y) • d y)

-- Q. The W¹² × W¹² → W¹¹ product rule applied to glued extensions.
axiom square_trace (x : E8) (r : ℝ) (hr : 0 < r) :
  let U := ball x r
  ∀ u v g d, H1 U u g → H1 U v d → SameTrace U u v g d →
    SameTrace U (fun y => u y ^ 2) (fun y => v y ^ 2)
      (fun y => (2*u y) • g y) (fun y => (2*v y) • d y)

theorem balls : SobolevOnBalls := fun x r hr =>
  ⟨hardy_ball x r hr,trunc_trace x r hr,square_trace x r hr,weighted_green x r hr⟩

end Cone.Literature
