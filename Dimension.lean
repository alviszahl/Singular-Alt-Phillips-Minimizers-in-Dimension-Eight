import GlobalMinimum
open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Dim
open Cal Window Vertex
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def weakD (U : Set (E n)) (u : E n → ℝ) (g : E n → E n) :=
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ e : E n, (∫ x in U, u x * (fderiv ℝ φ x e)) =
      -(∫ x in U, φ x * ⟪g x,e⟫)

def admissible (U : Set (E n)) (γ : ℝ) (u : E n → ℝ) (g : E n → E n) :=
  Measurable u ∧ Measurable g ∧ MemLp u 2 (volume.restrict U) ∧
  MemLp g 2 (volume.restrict U) ∧ weakD U u g ∧
  (∀ᵐ x ∂volume.restrict U, 0 ≤ u x) ∧ IntegrableOn (fun x => W γ (u x)) U

def regularAt (S : Set (E n)) (x : E n) :=
  ∃ φ : E n → ℝ, ContDiffAt ℝ 1 φ x ∧ fderiv ℝ φ x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, (y ∈ S ↔ φ y = 0)

def singularExample (n : ℕ) (γ : ℝ) :=
  ∃ (p : E n) (r : ℝ) (u : E n → ℝ) (g : E n → E n), 0 < r ∧
    ContinuousOn u (ball p r) ∧ (∀ x ∈ ball p r, 0 ≤ u x) ∧
    admissible (ball p r) γ u g ∧
    (∀ v d, admissible (ball p r) γ v d →
      weakD univ ((ball p r).indicator (v-u)) ((ball p r).indicator (d-g)) →
      (∫ x in ball p r, ‖g x‖^2 + W γ (u x)) ≤
        ∫ x in ball p r, ‖d x‖^2 + W γ (v x)) ∧
    ∃ z ∈ ball p r, z ∈ frontier {y | 0 < u y} ∧ ¬ regularAt (frontier {y | 0 < u y}) z

axiom deSilvaSavin_1_1 : ∃ η : ℝ, 0 < η ∧ ∀ q ∈ Ioo (2-η) (2:ℝ),
  ∀ n : ℕ, 0 < n → n ≤ 7 → ¬ singularExample n (-q)

theorem eight {γ R κ : ℝ} (h : SingularMinimum blocks γ R κ) : singularExample 8 γ := by
  obtain ⟨_,u,g,_,_,_,c,hp,_,_,hs,_,hm⟩ := h
  have m := (hm 0 1 one_pos).1
  have f := m.1
  refine ⟨0,1,u,g,one_pos,c.continuousOn,fun x _ => hp x,
    ⟨f.val_meas,f.grad_meas,f.val_L2,f.grad_L2,f.weak,f.pos,f.pot⟩,?_,
    0,mem_ball_self one_pos,hs.1,?_⟩
  · rintro v d ⟨a,b,l,k,w,p,t⟩ tr
    exact (m.2 v d ⟨⟨a,b,l,k,w⟩,p,t⟩ tr).1
  · rintro ⟨φ,d,ne,eq⟩
    exact ne (hs.2 φ _ (d.differentiableAt le_rfl).hasFDerivAt
      (eq.mono fun _ e => e.mp))

theorem critical {γ η R κ : ℝ} (low : ∀ q ∈ Ioo (2-η) (2:ℝ),
    ∀ n : ℕ, 0 < n → n ≤ 7 → ¬ singularExample n (-q))
    (near : γ ∈ Ioo (-2:ℝ) (-2+η)) (h : SingularMinimum blocks γ R κ) :
    IsLeast {n : ℕ | 0 < n ∧ singularExample n γ} 8 := by
  refine ⟨⟨by decide,eight h⟩,?_⟩
  rintro n ⟨hn,ex⟩
  by_contra! lt
  have b := low (-γ) ⟨by linarith [near.2],by linarith [near.1]⟩ n hn (by omega)
  exact b (by rwa [neg_neg])

