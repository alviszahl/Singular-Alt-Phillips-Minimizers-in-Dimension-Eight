import Angular
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Cone.Angular
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
abbrev Pair (μ : Measure X) := L2 μ × L2 μ

def Q (lam : ℝ) (u : Pair μ) := ‖u.2‖^2 - lam*‖u.1‖^2
def J (lam γ : ℝ) (u : Pair μ) := Q lam u + (cost γ u.1).toReal

theorem q_bound {lam : ℝ} (hl : lam ≤ 4) (u : Pair μ)
    (p : 5*‖u.1‖^2 ≤ ‖u.2‖^2) : ‖u‖^2 ≤ 5*Q lam u := by
  unfold Q
  rw [Prod.norm_def]
  have h := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖u.1‖)
  rcases le_total ‖u.1‖ ‖u.2‖ with a|a
  · rw [max_eq_right a]; linarith
  · rw [max_eq_left a]; linarith [sq_nonneg ‖u.1‖]

theorem quad_mid (lam : ℝ) (u v : Pair μ) :
    2*Q lam ((1/2:ℝ) • (u+v)) + Q lam (u-v)/2 = Q lam u + Q lam v := by
  have a := parallelogram_law_with_norm ℝ u.1 v.1
  have b := parallelogram_law_with_norm ℝ u.2 v.2
  simp only [Q,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [b,congrArg (fun t => lam*t) a]

theorem mid_finite {γ : ℝ} (hg : γ < 0) {u v : L2 μ}
    (hu : cost γ u ≠ ⊤) (hv : cost γ v ≠ ⊤) :
    cost γ ((1/2:ℝ) • (u+v)) ≠ ⊤ ∧
    2*(cost γ ((1/2:ℝ) • (u+v))).toReal ≤ (cost γ u).toReal + (cost γ v).toReal := by
  have l := mid_cost hg u v
  have t := ENNReal.add_ne_top.mpr ⟨hu,hv⟩
  have m := ne_top_of_le_ne_top t l
  have a := (ENNReal.toReal_le_toReal m t).mpr l
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hu hv] at a
  refine ⟨fun e => m ?_,by simpa using a⟩
  rw [e,ENNReal.mul_top (by norm_num)]

theorem graph_minimum (G : Submodule ℝ (Pair μ)) (closed : IsClosed (G : Set (Pair μ)))
    (poincare : ∀ u ∈ G, 5*‖u.1‖^2 ≤ ‖u.2‖^2)
    {lam γ : ℝ} (hl : lam ≤ 4) (hg : γ < 0)
    (test : ∃ u ∈ G, cost γ u.1 ≠ ⊤) :
    ∃! u : Pair μ, (u ∈ G ∧ cost γ u.1 ≠ ⊤) ∧
      ∀ v : Pair μ, (v ∈ G ∧ cost γ v.1 ≠ ⊤) → J lam γ u ≤ J lam γ v := by
  let D : Set (Pair μ) := {u | u ∈ G ∧ cost γ u.1 ≠ ⊤}
  refine Minimum.exists_unique (D:=D) (J:=J lam γ) (c:=1/10) (by norm_num) ?_ ?_ ?_ ?_
  · obtain ⟨u,h,k⟩ := test
    exact ⟨u,h,k⟩
  · intro u hu
    exact add_nonneg (by linarith [q_bound hl u (poincare u hu.1),sq_nonneg ‖u‖])
      ENNReal.toReal_nonneg
  · intro t
    apply IsSeqClosed.isClosed
    intro f u h hfu
    have gu := closed.mem_of_tendsto hfu (Eventually.of_forall fun n => (h n).1.1)
    have c : Continuous (fun x : Pair μ => t-Q lam x) := by unfold Q; fun_prop
    have lim := (c.tendsto u).comp hfu
    have a (n : ℕ) : (cost γ (f n).1).toReal ≤ t-Q lam (f n) :=
      le_sub_iff_add_le'.mpr (h n).2
    have pos : 0 ≤ t-Q lam u := ge_of_tendsto lim
      (Eventually.of_forall fun n => ENNReal.toReal_nonneg.trans (a n))
    have b := closed_cost (γ:=γ) (continuous_fst.continuousAt.tendsto.comp hfu) lim
      (fun n => by
        change cost γ (f n).1 ≤ ENNReal.ofReal (t-Q lam (f n))
        exact (ENNReal.ofReal_toReal (h n).1.2).symm.le.trans (ENNReal.ofReal_le_ofReal (a n)))
    have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top b
    refine ⟨⟨gu,fin⟩,?_⟩
    have k := (ENNReal.toReal_le_toReal fin ENNReal.ofReal_ne_top).mpr b
    rw [ENNReal.toReal_ofReal pos] at k
    exact le_sub_iff_add_le'.mp k
  · intro u hu v hv
    obtain ⟨fin,cmp⟩ := mid_finite hg hu.2 hv.2
    refine ⟨(1/2:ℝ) • (u+v),⟨G.smul_mem _ (G.add_mem hu.1 hv.1),fin⟩,?_⟩
    have a := q_bound hl (u-v) (poincare _ (G.sub_mem hu.1 hv.1))
    rw [dist_eq_norm]
    unfold J
    simp only [Prod.smul_fst,Prod.fst_add]
    linarith only [a,quad_mid lam u v,cmp]
end Cone.Angular
#print axioms Cone.Angular.graph_minimum
#print axioms Cone.Angular.positivity_ae
