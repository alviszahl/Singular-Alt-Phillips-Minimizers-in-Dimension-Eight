import Mathlib.Analysis.Calculus.Deriv.Mul
import Vertex
import Mathlib.Tactic.Linarith
open Filter Topology
namespace Cone
abbrev Four := EuclideanSpace ℝ (Fin 4)
abbrev Pair := Four × Four

/-- Every local differentiable defining function of the cone has zero
differential at the origin. The product norm gives the usual topology. -/
theorem singular_vertex {a : ℝ} (ha : 0 < a) {φ : Pair → ℝ} {L : Pair →L[ℝ] ℝ}
    (der : HasFDerivAt φ L 0)
    (trace : ∀ᶠ p in 𝓝 (0 : Pair), ‖p.2‖ = a*‖p.1‖ → φ p = 0) : L = 0 := by
  have ray : ∀ v : Pair, ‖v.2‖ = a*‖v.1‖ → L v = 0 := by
    intro v hv
    have line : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have h : HasDerivAt (fun t : ℝ => φ (t • v)) (L v) 0 :=
      (show HasFDerivAt φ L ((0:ℝ) • v) by simpa using der).comp_hasDerivAt 0 line
    have lim : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using line.continuousAt.tendsto
    have eq : (fun t : ℝ => φ (t • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [lim.eventually trace] with t ht
      apply ht
      simp only [Prod.smul_snd,Prod.smul_fst,norm_smul,hv]
      ring
    exact h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq eq)
  have axes (x : Four) : L (x,0) = 0 ∧ L (0,x) = 0 := by
    have p := ray (x,a • x) (by simp [norm_smul,abs_of_pos ha])
    have q := ray (x,-(a • x)) (by simp [norm_smul,abs_of_pos ha])
    rw [show (x,a • x) = (x,0) + a • ((0,x) : Pair) by simp,map_add,map_smul,
      smul_eq_mul] at p
    rw [show (x,-(a • x)) = (x,0) - a • ((0,x) : Pair) by simp,map_sub,map_smul,
      smul_eq_mul] at q
    exact ⟨by linarith, (mul_eq_zero.mp (show a * L (0,x) = 0 by linarith)).resolve_left ha.ne'⟩
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  change L (x,y) = 0
  rw [show ((x,y) : Pair) = (x,0)+(0,y) by simp,map_add,(axes x).1,(axes y).2,add_zero]
end Cone
#print axioms Cone.singular_vertex
