import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
open Real Set Filter Topology
noncomputable section
namespace Cone.Rational

theorem inverse_curve {z v q : ℝ → ℝ} {H h : ℝ}
    (hh : h ∈ Ioo 0 H) (zero : z 0 = 0) (cz : ContinuousOn z (Icc 0 H))
    (diff : ∀ x ∈ Ioo 0 H, HasDerivAt z (v x) x ∧ 0 < v x ∧ HasDerivAt v (q x) x) :
    ∃ g : ℝ → ℝ, g (z h) = h ∧ Tendsto g (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ y in 𝓝[>] (0:ℝ), z (g y) = y) ∧
      ∀ y ∈ Ioc 0 (z h), g y ∈ Ioo 0 H ∧ z (g y) = y ∧
        HasDerivAt (fun t => v (g t)^2) (2*q (g y)) y := by
  have H0 := hh.1.trans hh.2
  have mon : StrictMonoOn z (Icc 0 H) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cz
    rw [interior_Icc]
    intro x hx
    rw [(diff x hx).1.deriv]
    exact (diff x hx).2.1
  let g := Function.invFunOn z (Icc 0 H)
  have left : LeftInvOn g z (Icc 0 H) := mon.injOn.leftInvOn_invFunOn
  have img := cz.image_Icc_of_monotoneOn H0.le mon.monotoneOn
  rw [zero] at img
  have right : ∀ y ∈ Icc 0 (z H), g y ∈ Icc 0 H ∧ z (g y) = y := by
    rw [← img]
    exact fun _ hy => Function.invFunOn_pos hy
  have cg : ContinuousOn g (Icc 0 (z H)) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨z '' (Icc 0 H ∩ t),
      ((isCompact_Icc.inter_right ht).image_of_continuousOn (cz.mono inter_subset_left)).isClosed,?_⟩
    ext y
    constructor
    · rintro ⟨hy,hz⟩
      exact ⟨⟨g y,⟨(right y hz).1,hy⟩,(right y hz).2⟩,hz⟩
    · rintro ⟨⟨x,⟨hx,htx⟩,rfl⟩,hy⟩
      exact ⟨show g (z x) ∈ t by rw [left hx]; exact htx,hy⟩
  have a : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr H0.le
  have b : H ∈ Icc 0 H := right_mem_Icc.mpr H0.le
  have c := Ioo_subset_Icc_self hh
  have top : 0 < z H := zero ▸ mon a b H0
  have mid : 0 < z h := zero ▸ mon a c hh.1
  have inside : ∀ y ∈ Ioc 0 (z h), g y ∈ Ioo 0 H ∧ z (g y) = y ∧ y < z H := by
    intro y hy
    have yH := hy.2.trans_lt (mon c b hh.2)
    obtain ⟨hy',eq⟩ := right y ⟨hy.1.le,yH.le⟩
    exact ⟨⟨(mon.lt_iff_lt a hy').mp (by rw [zero,eq]; exact hy.1),
      (mon.lt_iff_lt hy' b).mp (by rw [eq]; exact yH)⟩,eq,yH⟩
  have ev := Ioc_mem_nhdsGT mid
  refine ⟨g,left c,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,?_,?_⟩
  · have g0 := left a
    rw [zero] at g0
    have h0 := cg 0 (left_mem_Icc.mpr top.le)
    unfold ContinuousWithinAt at h0
    rw [g0] at h0
    exact h0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT top))
  · filter_upwards [ev] with y hy using (inside y hy).1.1
  · filter_upwards [ev] with y hy using (inside y hy).2.1
  intro y hy
  obtain ⟨gy,eq,upper⟩ := inside y hy
  obtain ⟨dz,pos,dv⟩ := diff (g y) gy
  have nh := Icc_mem_nhds hy.1 upper
  have dg : HasDerivAt g (v (g y))⁻¹ y :=
    HasDerivAt.of_local_left_inverse (cg.continuousAt nh) dz pos.ne'
      (by filter_upwards [nh] with t ht using (right t ht).2)
  refine ⟨gy,eq,?_⟩
  have d := (dv.comp y dg).mul (dv.comp y dg)
  simp only [Function.comp_apply,Function.comp_def] at d
  simp only [sq]
  convert d using 1
  field_simp
  ring
end Cone.Rational
#print axioms Cone.Rational.inverse_curve
