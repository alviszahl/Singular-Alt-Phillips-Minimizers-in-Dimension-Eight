import Representative
import Mathlib.MeasureTheory.Function.ContinuousMapDense
open MeasureTheory Filter Set Real Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular

theorem arc_finite (L : ℝ) : IsFiniteMeasure (arc L) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  simpa using power_integral (L:=L) (a:=0) (by norm_num)

theorem primitive_test {L : ℝ} (a : L2 (arc L))
    {g : ℝ → ℝ} (cg : Continuous g) (eg : ⇑a =ᵐ[arc L] g) (ng : ∀ t, 0 ≤ g t) :
    ∃ b : L2 (arc L), (b,-a) ∈ space L ∧ 0 ≤ᵐ[arc L] ⇑b := by
  let f := fun x => ∫ t in x..L, g t
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_left (cg.intervalIntegrable x L)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).continuousAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cf.continuousOn (s:=Icc 0 L))
  have mf := bounded_lp (L:=L) (C:=C) cf.measurable (fun t ht => hC t (Ioc_subset_Icc_self ht))
  refine ⟨mf.toLp f,?_,?_⟩
  · apply (core L).le_topologicalClosure
    refine ⟨f,fun t => -g t,cf.continuousOn,by simp [f],?_,mf.coeFn_toLp,?_⟩
    · intro x _
      exact intervalIntegral.integral_hasDerivAt_left (cg.intervalIntegrable x L)
        (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
    · filter_upwards [Lp.coeFn_neg a,eg] with x hx hg
      exact hx.trans (congrArg Neg.neg hg)
  · filter_upwards [mf.coeFn_toLp,arc_mem L] with x hx h
    rw [hx]
    exact intervalIntegral.integral_nonneg h.2 fun t _ => ng t

theorem derivative_sign {L lam : ℝ} (hn : 0 ≤ lam) {u : Pair (arc L)}
    (pos : ∀ᵐ x ∂arc L, 0 < u.1 x)
    (suph : ∀ v ∈ space L, 0 ≤ᵐ[arc L] ⇑v.1 → lam*⟪u.1,v.1⟫ ≤ ⟪u.2,v.2⟫) :
    ∀ᵐ x ∂arc L, u.2 x ≤ 0 := by
  letI := arc_finite L
  let S := {a : L2 (arc L) | ⟪u.2,Lp.posPart a⟫ ≤ 0}
  have closed : IsClosed S := isClosed_le
    (continuous_const.inner Lp.continuous_posPart) continuous_const
  have dense := BoundedContinuousFunction.toLp_denseRange ℝ (arc L) ℝ (p:=2) (by norm_num)
  have sub : range (BoundedContinuousFunction.toLp 2 (arc L) ℝ) ⊆ S := by
    rintro _ ⟨g,rfl⟩
    let a := BoundedContinuousFunction.toLp 2 (arc L) ℝ g
    have eq : ⇑(Lp.posPart a) =ᵐ[arc L] fun x => max (g x) 0 := by
      filter_upwards [Lp.coeFn_posPart a,BoundedContinuousFunction.coeFn_toLp 2 (arc L) ℝ g]
        with x hx hg
      rw [hx,show a x = g x from hg]
    obtain ⟨b,hb,nb⟩ := primitive_test _ (g.continuous.max continuous_const) eq
      (fun _ => le_max_right _ _)
    have h : 0 ≤ ⟪u.1,b⟫ := by
      rw [L2.inner_def]
      apply integral_nonneg_of_ae
      filter_upwards [pos,nb] with x hx hy
      exact mul_nonneg hy hx.le
    have q : lam*⟪u.1,b⟫ ≤ ⟪u.2,-Lp.posPart a⟫ := suph _ hb nb
    rw [inner_neg_right] at q
    change ⟪u.2,Lp.posPart a⟫ ≤ 0
    linarith [mul_nonneg hn h]
  have q : ⟪u.2,Lp.posPart u.2⟫ ≤ 0 := closure_minimal sub closed (dense u.2)
  have e : ⟪u.2,Lp.posPart u.2⟫ = ‖Lp.posPart u.2‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_posPart u.2] with x hx
    rcases le_total (u.2 x) 0 with h|h
    · simp [hx,max_eq_right h]
    · simp [hx,max_eq_left h]
  have z : Lp.posPart u.2 = 0 := norm_eq_zero.mp (by nlinarith)
  have t := Lp.coeFn_posPart u.2
  rw [z] at t
  filter_upwards [t,Lp.coeFn_zero ℝ 2 (arc L)] with x hx hz
  exact (le_max_left _ _).trans (hx.symm.trans hz).le

theorem unweight {L : ℝ} (hL : L < π/2) {P : ℝ → Prop} (h : ∀ᵐ x ∂arc L, P x) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 L), P x := by
  filter_upwards [(ae_withDensity_iff md).mp h,ae_restrict_mem measurableSet_Ioc]
    with x hx hm
  exact hx (ENNReal.ofReal_pos.mpr (weight_pos hL hm)).ne'

theorem rep_decreasing {L : ℝ} (hL : L < π/2) (hc : -1/20 ≤ cos (2*L))
    {u : Pair (arc L)} (sign : ∀ᵐ x ∂arc L, u.2 x ≤ 0) :
    AntitoneOn (rep u) (Ioc 0 L) := by
  intro x hx y hy xy
  have i (t : ℝ) (ht : t ∈ Ioc 0 L) : IntervalIntegrable (⇑u.2) volume t L := by
    obtain ⟨a,ha⟩ := tail_test hL ht
    exact (ha u.2 _ EventuallyEq.rfl hc).1
  have iy := i y hy
  have ix := (i x hx).trans iy.symm
  have h : (∫ t in x..y, u.2 t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le xy]
    exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc hx.1.le hy.2) (unweight hL sign))
  unfold rep
  rw [← intervalIntegral.integral_add_adjacent_intervals ix iy]
  linarith

theorem rep_positive {L : ℝ} (hL : L < π/2) {u : Pair (arc L)}
    (eq : ⇑u.1 =ᵐ[arc L] rep u) (pos : ∀ᵐ x ∂arc L, 0 < u.1 x)
    (dec : AntitoneOn (rep u) (Ioc 0 L)) :
    ∀ x ∈ Ioo 0 L, 0 < rep u x := by
  intro x hx
  have a : ∀ᵐ y ∂volume.restrict (Ioc x L), 0 < rep u y ∧ y ∈ Ioc x L := by
    apply Eventually.and _ (ae_restrict_mem measurableSet_Ioc)
    apply ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hx.1.le)
    apply unweight hL
    filter_upwards [eq,pos] with y hy hp
    exact hy ▸ hp
  haveI : NeZero (volume.restrict (Ioc x L)) :=
    ⟨by simp [Measure.restrict_eq_zero,Real.volume_Ioc,hx.2]⟩
  obtain ⟨y,py,hy⟩ := a.exists
  exact py.trans_le (dec (Ioo_subset_Ioc_self hx) ⟨hx.1.trans hy.1,hy.2⟩ hy.1.le)

#print axioms derivative_sign
#print axioms rep_positive
