import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
open Set Filter Topology
namespace Cone.Minimum
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

-- D is the finite-energy domain. No closedness of D is imposed.
theorem exists_unique {D : Set X} {J : X → ℝ} {c : ℝ}
    (hc : 0 < c) (hne : D.Nonempty) (lower : ∀ x ∈ D, 0 ≤ J x)
    (closed : ∀ t : ℝ, IsClosed {x | x ∈ D ∧ J x ≤ t})
    (mid : ∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D,
      2*J z+c*dist x y^2 ≤ J x+J y) :
    ∃! x, x ∈ D ∧ ∀ y ∈ D, J x ≤ J y := by
  have bd : BddBelow (J '' D) := ⟨0,by rintro _ ⟨x,hx,rfl⟩; exact lower x hx⟩
  obtain ⟨r,_,hr,hmem⟩ := exists_seq_tendsto_sInf (hne.image J) bd
  choose f hf eq using hmem
  have small : ∀ t : ℝ, sInf (J '' D) < t → ∀ᶠ i in atTop, J (f i) < t := by
    intro t ht
    simp_rw [eq]
    exact (tendsto_order.mp hr).2 _ ht
  have cauchy : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (small (sInf (J '' D)+c*ε^2/2) (by have := mul_pos hc (sq_pos_of_pos he); linarith))
    refine ⟨N,fun i hi j hj => ?_⟩
    obtain ⟨z,hz,hm⟩ := mid _ (hf i) _ (hf j)
    have hlo := csInf_le bd (mem_image_of_mem J hz)
    by_contra! bad
    have aux := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le bad 2) hc.le
    linarith [hN i hi,hN j hj]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cauchy
  have lim : ∀ t : ℝ, sInf (J '' D) < t → x ∈ D ∧ J x ≤ t := by
    intro t ht
    exact (closed t).mem_of_tendsto hx ((small t ht).mono fun i hi => ⟨hf i,hi.le⟩)
  have xd := (lim _ (lt_add_one (sInf (J '' D)))).1
  have optimal : ∀ y ∈ D, J x ≤ J y := by
    intro y hy
    have hh := csInf_le bd (mem_image_of_mem J hy)
    by_contra! bad
    have := (lim ((J y + J x)/2) (by linarith)).2
    linarith
  refine ⟨x,⟨xd,optimal⟩,?_⟩
  rintro y ⟨hy,oy⟩
  obtain ⟨z,hz,hm⟩ := mid _ hy _ xd
  by_contra ne
  have := mul_pos hc (sq_pos_of_pos (dist_pos.mpr ne))
  linarith [optimal z hz,oy z hz]
end Cone.Minimum
#print axioms Cone.Minimum.exists_unique
