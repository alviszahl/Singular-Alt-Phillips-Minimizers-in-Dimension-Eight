import AxisBounds
open MeasureTheory Filter Set Real Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular.RegularData
open Cone.Coercive Cone.Window
variable {L γ : ℝ} {u : Pair (arc L)}

def profile (γ : ℝ) (u : Pair (arc L)) (x : ℝ) :=
  -(∫ t in x..L, velocity γ u t)

variable (d : RegularData γ u)
include d

theorem profileCont : ContinuousOn (profile γ u) (Icc 0 L) := by
  obtain ⟨b,pb,hb⟩ := exists_between (lt_min d.hl (show 0 < π/4 by positivity))
  have bl := (lt_min_iff.mp hb).1
  obtain ⟨C,_,hc⟩ := d.velocityBound ⟨pb,bl⟩ (lt_min_iff.mp hb).2.le
  have cb := d.contVelocity.mono (show Ioc 0 b ⊆ Ioo 0 L from
    fun _ ht => ⟨ht.1,ht.2.trans_lt bl⟩)
  have i : IntervalIntegrable (velocity γ u) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pb.le]
    apply IntegrableOn.of_bound measure_Ioc_lt_top (cb.aestronglyMeasurable measurableSet_Ioc) C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hc x hx
  have j := i.trans (d.rep_formula ⟨pb,bl.le⟩).1
  have k : IntegrableOn (velocity γ u) (uIcc 0 L) := by
    rw [uIcc_of_le d.hl.le,integrableOn_Icc_iff_integrableOn_Ioc]
    exact j.1
  simpa only [uIcc_of_le d.hl.le,profile] using
    (intervalIntegral.continuousOn_primitive_interval_left k).neg

theorem linearBound {b : ℝ} (hb : b ∈ Ioo 0 L) (small : b ≤ π/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc 0 b, |velocity γ u x| ≤ C*x := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn d.profileCont
  have pb := d.pos b hb
  have ng := neg_pos.mpr d.hg
  have pl : 0 < lam γ := by
    have : 0 < 2-γ := by linarith [d.hg]
    unfold lam beta
    positivity
  let A := lam γ * max M 1 + (-γ/2)*rep u b^(γ-1)
  have pa : 0 < A := by unfold A; positivity
  refine ⟨8*A,by positivity,?_⟩
  intro x hx
  rcases hx.1.eq_or_lt with e|px
  · subst x; simp [velocity,flow]
  have xl : x ∈ Ioo 0 L := ⟨px,hx.2.trans_lt hb.2⟩
  have pp := weight_pos d.hL (Ioo_subset_Ioc_self xl)
  have bound : ∀ t ∈ Ioo 0 x, |force γ u t| ≤ A*x^3 := by
    intro t ht
    have tl : t ∈ Ioo 0 L := ⟨ht.1,ht.2.trans xl.2⟩
    have pt := d.pos t tl
    have hp := weight_pos d.hL (Ioo_subset_Ioc_self tl)
    have hi : rep u t ≤ max M 1 := by
      rw [(d.rep_formula (Ioo_subset_Ioc_self tl)).2]
      exact (le_abs_self (profile γ u t)).trans
        ((hM t (Ioo_subset_Icc_self tl)).trans (le_max_left _ _))
    have low := d.dec (Ioo_subset_Ioc_self tl) (Ioo_subset_Ioc_self hb) (ht.2.le.trans hx.2)
    have r := Real.rpow_le_rpow_of_nonpos pb low (show γ-1 ≤ 0 by linarith [d.hg])
    have k := (cubic ht.1 (ht.2.le.trans (hx.2.trans small))).2.trans
      (pow_le_pow_left₀ ht.1.le ht.2.le 3)
    unfold force
    rw [sub_eq_add_neg,← neg_mul,← neg_div,abs_of_pos (by positivity),mul_comm A]
    exact mul_le_mul k (add_le_add (mul_le_mul_of_nonneg_left hi pl.le)
      (mul_le_mul_of_nonneg_left r (by positivity))) (by positivity) (by positivity)
  rw [velocity,abs_div,abs_neg,abs_of_pos pp,div_le_iff₀ pp]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs px.le)
  apply le_trans (intervalIntegral.integral_mono_on_of_le_Ioo px.le (d.intForce xl).abs
    (intervalIntegrable_const (c:=A*x^3)) bound)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (cubic px (hx.2.trans small)).1
    (show 0 ≤ A*x by positivity)]

theorem slopeCont : ContinuousOn (velocity γ u) (Ico 0 L) := by
  intro x hx
  rcases hx.1.eq_or_lt with e|px
  · subst x
    obtain ⟨b,pb,hb⟩ := exists_between (lt_min d.hl (show 0 < π/4 by positivity))
    obtain ⟨C,pc,hc⟩ := d.linearBound ⟨pb,(lt_min_iff.mp hb).1⟩ (lt_min_iff.mp hb).2.le
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    refine ⟨min b (ε/C),lt_min pb (div_pos he pc),?_⟩
    intro y hy h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1,lt_min_iff] at h
    rw [Real.dist_eq,show velocity γ u 0 = 0 by simp [velocity,flow],sub_zero]
    exact (hc y ⟨hy.1,h.1.le⟩).trans_lt (by simpa [mul_comm] using (lt_div_iff₀ pc).mp h.2)
  · have h : x ∈ Ioo 0 L := ⟨px,hx.2⟩
    exact (d.contVelocity.continuousAt (isOpen_Ioo.mem_nhds h)).continuousWithinAt

theorem solves : Barrier.Solves L (beta γ) γ (profile γ u) (velocity γ u) := by
  have eq : ∀ x ∈ Ioo 0 L, profile γ u x = rep u x :=
    fun _ h => (d.rep_formula (Ioo_subset_Ioc_self h)).2.symm
  refine ⟨⟨d.profileCont,d.slopeCont,?_,?_⟩,by simp [profile],?_⟩
  · intro x hx
    rw [eq x hx]
    exact d.pos x hx
  · intro x hx
    apply (d.derivRep hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using eq y hy
  · intro x hx
    have a := (d.derivFlow hx).neg
    have e : (fun t => p t * velocity γ u t) =ᶠ[𝓝 x] fun t => -flow γ u t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      unfold velocity
      have h := weight_pos d.hL (Ioo_subset_Ioc_self hy)
      field_simp
    apply (a.congr_of_eventuallyEq e).congr_deriv
    rw [eq x hx]
    unfold force lam
    ring

end Cone.Angular.RegularData
namespace Cone.Window
open Angular.RegularData

theorem classical_window : ∀ᶠ b in 𝓝[>] (π/4), π/4 < b ∧ b < π/2 ∧
    -1/20 ≤ cos (2*b) ∧ ∀ᶠ γ in 𝓝[>] (-2:ℝ), ∀ L ∈ Icc (π/4) b,
      (∀ t ∈ Barrier.arc, Barrier.B (beta γ,L) t ∈ Ioo (1/2) 5) ∧
      ∃! u, WeakProfile γ L u ∧
        Barrier.Solves L (beta γ) γ (profile γ u) (velocity γ u) := by
  filter_upwards [weak_window] with b h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  filter_upwards [h.2.2.2,Ioo_mem_nhdsGT (by norm_num : (-2:ℝ)<0)] with γ a g
  intro L hl
  obtain ⟨coef,u,hu,uniq⟩ := a L hl
  have pl : 0 < L := by linarith [hl.1,pi_pos]
  have ll := hl.2.trans_lt h.2.1
  have hc := h.2.2.1.trans (Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2*L by positivity) (by linarith [h.2.1]) (by linarith [hl.2]))
  exact ⟨coef,u,⟨hu,(Angular.regular_data pl ll hc g.2 hu).solves⟩,fun v hv => uniq v hv.1⟩

#print axioms classical_window
