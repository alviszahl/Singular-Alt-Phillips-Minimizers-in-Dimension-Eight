import Vector
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Cal
open Vertex
abbrev E8 := EuclideanSpace ℝ (Fin 8)
abbrev R8 := E8 → ℝ
abbrev Vec := E8 → E8
abbrev vol (U : Set E8) := (volume : Measure E8).restrict U

/-- Scalar test and constant directional derivative. -/
def Weak (U : Set E8) (u : R8) (g : Vec) : Prop :=
  ∀ φ : R8, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ e : E8, (∫ x in U, u x * (fderiv ℝ φ x e)) =
      -(∫ x in U, φ x * ⟪g x,e⟫)

structure H1 (U : Set E8) (u : R8) (g : Vec) : Prop where
  val_meas : Measurable u
  grad_meas : Measurable g
  val_L2 : MemLp u 2 (vol U)
  grad_L2 : MemLp g 2 (vol U)
  weak : Weak U u g

/-- On a ball, equality of traces by zero extension of the difference. -/
def SameTrace (U : Set E8) (u v : R8) (g d : Vec) : Prop :=
  Weak univ (U.indicator (v-u)) (U.indicator (d-g))

structure Finite (U : Set E8) (γ : ℝ) (u : R8) (g : Vec) : Prop extends H1 U u g where
  pos : ∀ᵐ x ∂vol U, 0 ≤ u x
  pot : Integrable (fun x => W γ (u x)) (vol U)

def energy (U : Set E8) (γ : ℝ) (u : R8) (g : Vec) :=
  ∫ x in U, ‖g x‖^2 + W γ (u x)

def Minimizes (U : Set E8) (γ : ℝ) (u : R8) (g : Vec) : Prop :=
  Finite U γ u g ∧ ∀ v d, Finite U γ v d → SameTrace U u v g d →
    energy U γ u g ≤ energy U γ v d ∧
    (energy U γ v d ≤ energy U γ u g → v =ᵐ[vol U] u)

/-- Distributional divergence of a locally integrable field. -/
def Div (F : Vec) (a : R8) : Prop :=
  ∀ φ : R8, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, fderiv ℝ φ x (F x)) = -(∫ x, φ x * a x)

structure Growth (F : Vec) (a : R8) (j : ℕ) : Prop where
  mF : Measurable F
  ma : Measurable a
  div : Div F a
  bound : ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂(volume : Measure E8),
    ‖F x‖ * ‖x‖^j ≤ C ∧ |a x| * ‖x‖^(j+1) ≤ C

def trunc (m δ u : ℝ) := if δ < u then u^m-δ^m else 0
def slope (m δ u : ℝ) := if δ < u then m*u^(m-1) else 0
def product (F : Vec) (a : R8) (u : R8) (g : Vec) (x : E8) :=
  u x*a x + ⟪g x,F x⟫
def cutTerm (m δ : ℝ) (N : Vec) (a u : R8) (g : Vec) (x : E8) :=
  trunc m δ (u x)*a x + slope m δ (u x)*⟪g x,N x⟫

/-- Standard Sobolev facts used as explicit external parameters.
No profile, cone or free-boundary hypothesis occurs here. -/
structure SobolevFacts (U : Set E8) : Prop where
  hardy : ∀ u g, H1 U u g → MemLp (fun x => u x / ‖x‖) 2 (vol U)
  lipschitz : ∀ u v g d, H1 U u g → H1 U v d → SameTrace U u v g d →
    ∀ m δ : ℝ, 0 < m → m ≤ 1 → 0 < δ →
    SameTrace U (trunc m δ ∘ u) (trunc m δ ∘ v)
      (fun x => slope m δ (u x) • g x) (fun x => slope m δ (v x) • d x)
  squareTrace : ∀ u v g d, H1 U u g → H1 U v d → SameTrace U u v g d →
    SameTrace U (fun x => u x ^ 2) (fun x => v x ^ 2)
      (fun x => (2*u x) • g x) (fun x => (2*v x) • d x)
  green : ∀ (F : Vec) (a : R8) (j : ℕ), j ≤ 1 → Growth F a j →
    ∀ (w : R8) (h : Vec), Weak univ (U.indicator w) (U.indicator h) →
    Integrable w (vol U) → Integrable h (vol U) →
    Integrable (fun x => w x / ‖x‖^(j+1)) (vol U) →
    Integrable (fun x => ‖h x‖ / ‖x‖^j) (vol U) →
    Integrable (product F a w h) (vol U) ∧ (∫ x in U, product F a w h x) = 0
end Cone.Cal
