import Coercive
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Real Set Filter Topology
noncomputable section
namespace Cone.Coercive

theorem maximum {L : ℝ} {F H D : ℝ → ℝ}
    (cf : ContinuousOn F (Icc 0 L)) (endpt : F L ≤ 0)
    (axis : H 0 = 0) (ch : ContinuousOn H (Ico 0 L))
    (diff : ∀ x ∈ Ioo 0 L, HasDerivAt F (D x) x ∧ (H x = 0 ↔ D x = 0) ∧
      (0 < H x → 0 < D x) ∧ (0 < F x → 0 < deriv H x)) :
    ∀ x ∈ Icc 0 L, F x ≤ 0 := by
  intro x hx
  obtain ⟨a,ha,best⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ cf
  by_contra! pos
  have pa := pos.trans_le (best hx)
  have al : a < L := lt_of_le_of_ne ha.2 (by intro e; rw [e] at pa; exact (not_lt.mpr endpt) pa)
  have ha0 : H a = 0 := by
    rcases ha.1.eq_or_lt with h|h
    · rw [← h,axis]
    have m : IsLocalMax F a := best.isLocalMax (Icc_mem_nhds h al)
    exact (diff a ⟨h,al⟩).2.1.mpr (m.hasDerivAt_eq_zero (diff a ⟨h,al⟩).1)
  have nh : Icc 0 L ∈ 𝓝[>] a :=
    mem_of_superset (Ioc_mem_nhdsGT al) (fun _ ht => ⟨ha.1.trans ht.1.le,ht.2⟩)
  have lim : Tendsto F (𝓝[>] a) (𝓝 (F a)) := (cf a ha).mono_left (nhdsWithin_le_of_mem nh)
  obtain ⟨b,ab,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((lim.eventually (lt_mem_nhds pa)).and (Ioo_mem_nhdsGT al))
  obtain ⟨y,ay,yb⟩ := exists_between (show a < b from ab)
  have yl := (s (show y ∈ Ioo a b from ⟨ay,yb⟩)).2.2
  have sy : Icc a y ⊆ Icc 0 L := Icc_subset_Icc ha.1 yl.le
  have dy : ∀ t ∈ Ioo a y, 0 < D t := by
    intro t ht
    have t0 := ha.1.trans_lt ht.1
    have tl := ht.2.trans yl
    apply (diff t ⟨t0,tl⟩).2.2.1
    have inc : StrictMonoOn H (Icc a t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (ch.mono (fun _ hu =>
        ⟨ha.1.trans hu.1,hu.2.trans_lt tl⟩))
      rw [interior_Icc]
      intro u hu
      exact (diff u ⟨ha.1.trans_lt hu.1,hu.2.trans tl⟩).2.2.2
        (s ⟨hu.1,hu.2.trans (ht.2.trans yb)⟩).1
    rw [← ha0]
    exact inc (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F D ay (cf.mono sy)
    (fun u hu => (diff u ⟨ha.1.trans_lt hu.1,hu.2.trans yl⟩).1)
  have pd := dy t ht
  rw [e] at pd
  exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (best (sy (right_mem_Icc.mpr ay.le)))) (sub_nonneg.mpr ay.le))) pd
end Cone.Coercive
#print axioms Cone.Coercive.maximum
