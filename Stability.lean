import Transport
import Viscosity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Window
open Cal

def stable (U : Set E8) (γ κ : ℝ) (u : R8) (g : Vec) :=
  ∀ X, testField U X → ∃ E : ℝ → ℝ, pathEnergy U γ u X E ∧
    HasDerivAt E 0 0 ∧ HasDerivAt (deriv E) (deriv (deriv E) 0) 0 ∧
    IntegrableOn (fun x => (⟪g x,X x⟫ / ‖x‖)^2) U ∧
    0 ≤ deriv (deriv E) 0 ∧ 2 * (beta γ * κ) * velocity U g X ≤ deriv (deriv E) 0

theorem stability {p : E8} {r γ κ : ℝ} (hr : 0 < r) (hg : γ < 0) (hk : 0 < κ)
    {u : R8} {g : Vec}
    (along : AlongAE u g) (pos : ∀ x, 0 ≤ u x)
    (hm : Minimizes (ball p r) γ u g)
    (gap : ∀ v d, Cal.Finite (ball p r) γ v d → SameTrace (ball p r) u v g d →
      beta γ * κ * (∫ y in ball p r, ((v y-u y)/‖y‖)^2) ≤
        energy (ball p r) γ v d - energy (ball p r) γ u g) :
    stable (ball p r) γ κ u g := by
  intro X h
  obtain ⟨E,z,m,d,dd,tay,lim⟩ := transport hr (Literature.hardy_ball p r hr) hm.1 h (ae_restrict_of_ae along) pos
  have lm : IsLocalMin E 0 := by
    filter_upwards [m] with t ht
    obtain ⟨a,f,e,tr⟩ := ht
    change E 0 ≤ E t
    rw [z,e]
    exact (hm.2 _ _ f tr).1
  have dz := lm.hasDerivAt_eq_zero d
  rw [dz] at d tay
  have hp : 0 < beta γ * κ := mul_pos (div_pos two_pos (by linarith)) hk
  have aux (b : ℝ) (hb : IntegrableOn (fun x => (⟪g x,X x⟫ / ‖x‖)^2) (ball p r) →
      b < velocity (ball p r) g X) :
      b ≤ deriv (deriv E) 0 / (2 * (beta γ * κ)) := by
    rw [le_div_iff₀ (mul_pos two_pos hp)]
    apply ge_of_tendsto tay
    filter_upwards [lim b hb, m.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht mt nt
    obtain ⟨a,f,e,tr⟩ := mt
    have nz : t ≠ 0 := nt
    rw [le_div_iff₀ (sq_pos_of_ne_zero nz),zero_mul,sub_zero,e,z]
    have ineq := (mul_le_mul_of_nonneg_left ht hp.le).trans (gap _ _ f tr)
    linarith only [ineq]
  have key := le_of_forall_lt_imp_le_of_dense (a₂ := velocity (ball p r) g X)
    (a₁ := deriv (deriv E) 0 / (2 * (beta γ * κ))) fun b hb => aux b (fun _ => hb)
  rw [le_div_iff₀ (mul_pos two_pos hp),mul_comm] at key
  refine ⟨E,?_,d,dd,?_,le_trans (mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _)) key,key⟩
  · filter_upwards [m] with t ht
    exact ⟨ht.choose,ht.choose_spec.1,ht.choose_spec.2.1⟩
  · by_contra hn
    obtain ⟨b,hb⟩ := exists_gt (deriv (deriv E) 0 / (2 * (beta γ * κ)))
    exact hb.not_ge (aux b (fun hi => (hn hi).elim))
#print axioms stability
