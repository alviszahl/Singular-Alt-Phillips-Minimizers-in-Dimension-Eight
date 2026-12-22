import Central
open Real Set Filter Topology
noncomputable section
namespace Cone.Barrier
open Coercive

/-- Exact domain comparison. Only the larger profile at the smaller
endpoint occurs on the right. No uniform derivative bound is used. -/
theorem nested {L R b γ : ℝ} {f v g u : ℝ → ℝ}
    (l : 0 < L) (r : L < R) (hl : L < π/2) (hc : -1/20 ≤ cos (2*L))
    (hg : γ < 0) (hb : 0 < b) (hu : b ≤ 3/5)
    (a : Solves L b γ f v) (d : Solves R b γ g u) :
    ∀ x ∈ Icc 0 L, f x ≤ g x ∧ g x-f x ≤ g L/w L*w x := by
  have lam : b*(b+6) ≤ 4 := by nlinarith
  have hk : 0 ≤ -γ/2 := by linarith
  have bnd : ClassicalArc L g u :=
    ⟨d.1.cont.mono (Icc_subset_Icc le_rfl r.le),d.1.slope.mono (Ico_subset_Ico le_rfl r.le),
      fun x hx => d.1.positive x ⟨hx.1,hx.2.trans r⟩,fun x hx => d.1.diff x ⟨hx.1,hx.2.trans r⟩⟩
  have p0 := d.1.positive L ⟨l,r⟩
  have wp := (bounds hl hc (right_mem_Icc.mpr l.le)).2.1
  intro x hx
  have le := semilinear hl hc (M:=0) le_rfl hk hg.le lam a.1 bnd
    (by rw [a.2.1]; linarith)
    (fun y hy => ⟨_,a.2.2 y hy,le_rfl⟩)
    (fun y hy => ⟨_,d.2.2 y ⟨hy.1,hy.2.trans r⟩,le_rfl⟩) x hx
  rw [zero_mul,sub_nonpos] at le
  refine ⟨le,semilinear hl hc (div_pos p0 wp).le hk hg.le lam bnd a.1 ?_
    (fun y hy => ⟨_,d.2.2 y ⟨hy.1,hy.2.trans r⟩,le_rfl⟩)
    (fun y hy => ⟨_,a.2.2 y hy,le_rfl⟩) x hx⟩
  rw [a.2.1,sub_zero,div_mul_cancel₀ _ wp.ne']
end Cone.Barrier
#print axioms Cone.Barrier.nested
