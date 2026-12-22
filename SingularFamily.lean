import ConstructWindow
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Cal

def blocks : Split := EuclideanSpace.finAddEquivProd (n:=4) (m:=4)

theorem blocks_sq (x : E8) : ‖x‖^2 = ‖(blocks x).1‖^2 + ‖(blocks x).2‖^2 := by
  let e : E8 ≃ₗᵢ[ℝ] WithLp 2 (Four × Four) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv (m:=4) (n:=4)).symm).trans (PiLp.sumPiLpEquivProdLpPiLp 2 _)
  exact (congrArg (fun t : ℝ => t^2) (e.norm_map x).symm).trans
    (WithLp.prod_norm_sq_eq_of_L2 (e x))

theorem exact_boundary {L : ℝ} (pl : 0 < L) (hl : L < π/2) :
    frontier (phase blocks L) = {x | ‖(blocks x).2‖ = tan L * ‖(blocks x).1‖} := by
  have c : Continuous (fun x => ‖(blocks x).2‖) := by fun_prop
  have b : Continuous (fun x => tan L * ‖(blocks x).1‖) := by fun_prop
  have o : IsOpen (phase blocks L) := isOpen_lt c b
  ext x
  constructor
  · intro hx
    rw [frontier,o.interior_eq] at hx
    have sub : phase blocks L ⊆ {y | ‖(blocks y).2‖ ≤ tan L * ‖(blocks y).1‖} :=
      fun y h => (show ‖(blocks y).2‖ < tan L * ‖(blocks y).1‖ from h).le
    exact le_antisymm (closure_minimal sub (isClosed_le c b) hx.1) (le_of_not_gt hx.2)
  · intro hx
    simpa using boundary blocks (Real.tan_pos_of_pos_of_lt_pi_div_two pl hl) (p:=blocks x) hx

def ConeProfile (s : Sizes) (γ L : ℝ) (u : R8) : Prop :=
  ∃ f v, Profiles s γ f v ∧ Family s γ f v ∧ L ∈ Icc (π/4) s.upper ∧
    endpoint s γ f v L = 0 ∧ L-π/4 ≤ s.R0*eps γ ∧
    u = candidate blocks γ L (f L) ∧ Continuous u ∧
    (∀ x t, 0 < t → u (t • x) = t^(beta γ)*u x) ∧
    {x | 0 < u x} = phase blocks L ∧ SingularAtZero u ∧
    frontier {x | 0 < u x} = {x | ‖(blocks x).2‖ = tan L * ‖(blocks x).1‖}

theorem singular_family :
    ∃ (s : Sizes) (L : ℝ → ℝ) (u : ℝ → R8), Ready s ∧
      (∀ᶠ γ in 𝓝[>] (-2:ℝ), ConeProfile s γ (L γ) (u γ)) ∧
      Tendsto L (𝓝[>] (-2:ℝ)) (𝓝 (π/4)) ∧
      Tendsto (fun γ => tan (L γ)) (𝓝[>] (-2:ℝ)) (𝓝 1) := by
  obtain ⟨s,r,w⟩ := stress_roots
  have a : ∀ᶠ γ in 𝓝[>] (-2:ℝ), ∃ L u, ConeProfile s γ L u := by
    filter_upwards [w,eventually_small s] with γ h g
    obtain ⟨f,v,L,p,q,hl,hz,_,hr⟩ := h
    have pl : 0 < L := by linarith [pi_pos,hl.1]
    have el := hl.2.trans_lt s.endangle
    have pf : ∀ θ ∈ Ico 0 L, 0 < f L (L-θ) := fun θ ht =>
      q.pos L hl _ ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
    have pe := phase_eq blocks pl el (beta γ) (f:=fun θ => f L (L-θ)) pf
    refine ⟨L,candidate blocks γ L (f L),f,v,p,q,hl,hz,hr,rfl,
      lift_continuous blocks pl el (exponents g).1 (q.classical L hl).1.cont
        (q.classical L hl).2.1,fun x _ ht => homogeneous _ _ _ _ x ht,pe,
      singular blocks pl el _ pf,?_⟩
    exact (congrArg frontier pe).trans (exact_boundary pl el)
  choose! L u h using (show ∀ γ ∈ {γ | ∃ L u, ConeProfile s γ L u},
    ∃ L u, ConeProfile s γ L u from fun _ e => e)
  have ev : ∀ᶠ γ in 𝓝[>] (-2:ℝ), ConeProfile s γ (L γ) (u γ) := a.mono h
  have lim : Tendsto L (𝓝[>] (-2:ℝ)) (𝓝 (π/4)) := by
    have c : ContinuousAt (fun γ => π/4+s.R0*eps γ) (-2) := by
      unfold eps beta m
      fun_prop (disch := norm_num)
    have t : Tendsto (fun γ => π/4+s.R0*eps γ) (𝓝[>] (-2:ℝ)) (𝓝 (π/4)) := by
      simpa [eps,beta,m] using c.continuousWithinAt (s:=Ioi (-2:ℝ)) |>.tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    · filter_upwards [ev] with γ hγ
      obtain ⟨_,_,_,_,hl,_⟩ := hγ
      exact hl.1
    · filter_upwards [ev] with γ hγ
      obtain ⟨_,_,_,_,_,_,hr,_⟩ := hγ
      exact sub_le_iff_le_add'.mp hr
  refine ⟨s,L,u,r,ev,lim,?_⟩
  have c := (Real.continuousAt_tan (x:=π/4)).mpr (by rw [cos_pi_div_four]; positivity)
  simpa [Function.comp_def,tan_pi_div_four] using c.tendsto.comp lim

#print axioms singular_family
