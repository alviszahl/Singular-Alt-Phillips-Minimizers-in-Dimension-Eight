import Geometry
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Cone.Window
open Cal Dim

def conclusion (γ R κ L : ℝ) (u : R8) (g : Vec) :=
  γ ∈ Ioo (-2:ℝ) 0 ∧ π/4 ≤ L ∧ L < π/2 ∧ L-π/4 ≤ R*(γ+2) ∧
  Continuous u ∧ (∀ x, 0 ≤ u x) ∧
  (∀ x t, 0 < t → u (t • x) = t^(beta γ)*u x) ∧
  {x | 0 < u x} = phase blocks L ∧ SingularAtZero u ∧
  (∀ x y, ‖x‖ = ‖y‖ → ‖(blocks x).1‖ = ‖(blocks y).1‖ →
    ‖(blocks x).2‖ = ‖(blocks y).2‖ → u x = u y) ∧
  (∀ p r, 0 < r → Minimizes (ball p r) γ u g ∧
    (∀ v d, Cal.Finite (ball p r) γ v d → SameTrace (ball p r) u v g d →
      beta γ * κ * (∫ x in ball p r, ((v x-u x)/‖x‖)^2) ≤
        energy (ball p r) γ v d - energy (ball p r) γ u g) ∧
    stable (ball p r) γ κ u g) ∧
  viscosity γ u ∧ ContDiff ℝ ∞ (defining L) ∧
  (∀ x, x ∈ frontier {y | 0 < u y} ↔ defining L x = 0) ∧
  (∀ x ∈ frontier {y | 0 < u y}, x ≠ 0 → fderiv ℝ (defining L) x ≠ 0) ∧
  IsLeast {n : ℕ | 0 < n ∧ singularExample n γ} 8

theorem paper :
    ∃ (η R κ : ℝ) (L : ℝ → ℝ) (u : ℝ → R8) (g : ℝ → Vec),
      0 < η ∧ 0 < R ∧ 0 < κ ∧ convergence L ∧
      ∀ γ ∈ Ioo (-2:ℝ) (-2+η), conclusion γ R κ (L γ) (u γ) (g γ) := by
  obtain ⟨δ,R,κ,p,r,k,w⟩ := strong_minimum
  obtain ⟨b,pb,low⟩ := deSilvaSavin_1_1
  let η := min 2 (min δ b)
  have pos : 0 < η := by unfold η; positivity
  have aux : ∀ γ ∈ Ioo (-2:ℝ) (-2+η), ∃ L u g, conclusion γ R κ L u g := by
    intro γ h
    have a := h.2
    unfold η at a
    rw [add_min,add_min,lt_min_iff,lt_min_iff] at a
    have range : γ ∈ Ioo (-2:ℝ) 0 := ⟨h.1,by linarith [a.1]⟩
    have z := w γ ⟨h.1,a.2.1⟩
    have dim := critical low ⟨h.1,a.2.2⟩ (forgetAlong z)
    obtain ⟨L,u,g,l,t,e,c,n,hom,ph,s,i,along,m⟩ := z
    obtain ⟨cd,eq,d⟩ := smooth_surface (tan_pos_of_pos_of_lt_pi_div_two
      (by linarith [pi_pos,l] : 0 < L) t)
    refine ⟨L,u,g,range,l,t,e,c,n,hom,ph,s,i,?_,
      deSilvaSavin_4_4 range c n (g := g) (fun x y h => (m x y h).1),
      cd,by rw [ph]; exact eq,by rw [ph]; exact d,dim⟩
    intro x y hy
    obtain ⟨minim,gap⟩ := m x y hy
    exact ⟨minim,gap,stability hy range.2 k along n minim gap⟩
  choose! L u g prop using aux
  refine ⟨η,R,κ,L,u,g,pos,r,k,converges ?_,prop⟩
  have ev : ∀ᶠ γ in 𝓝[>] (-2:ℝ), γ ∈ Ioo (-2:ℝ) (-2+η) :=
    Ioo_mem_nhdsGT (by linarith)
  have c : ContinuousAt (fun γ : ℝ => π/4 + R*(γ+2)) (-2) := by fun_prop
  have t : Tendsto (fun γ => π/4 + R*(γ+2)) (𝓝[>] (-2:ℝ)) (𝓝 (π/4)) := by
    simpa using c.continuousWithinAt (s:=Ioi (-2:ℝ)) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact ev.mono fun γ h => (prop γ h).2.1
  · exact ev.mono fun γ h => sub_le_iff_le_add'.mp (prop γ h).2.2.2.1

#print axioms paper
