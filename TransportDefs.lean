import WeakLines
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Window
open Cal

def velocity (U : Set E8) (g X : Vec) :=
  ∫ x in U, (⟪g x,X x⟫ / ‖x‖)^2

def moved (u : R8) (X : Vec) (t : ℝ) : R8 :=
  u ∘ Function.invFun (fun y => y + t • X y)

def testField (U : Set E8) (X : Vec) :=
  ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ tsupport X ⊆ U

def pathEnergy (U : Set E8) (γ : ℝ) (u : R8) (X : Vec) (E : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ d, Cal.Finite U γ (moved u X t) d ∧
    E t = energy U γ (moved u X t) d

