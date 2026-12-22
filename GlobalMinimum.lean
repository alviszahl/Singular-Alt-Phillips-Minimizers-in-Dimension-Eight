import Literature
open Real Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Cone.Window
open Cal

open scoped RealInnerProductSpace

def AlongAE (u : R8) (g : Vec) :=
  ∀ᵐ x ∂volume, ∀ (c : ℝ → E8) (v : E8), c 0 = x →
    HasDerivAt c v 0 → HasDerivAt (u ∘ c) ⟪g x,v⟫ 0

def StrongMinimum (T : Split) (γ R κ : ℝ) : Prop :=
  ∃ (L : ℝ) (u : R8) (g : Vec), π/4 ≤ L ∧ L < π/2 ∧ L-π/4 ≤ R*(γ+2) ∧
    Continuous u ∧ (∀ x, 0 ≤ u x) ∧
    (∀ x t, 0 < t → u (t • x) = t^(beta γ)*u x) ∧
    {x | 0 < u x} = phase T L ∧ SingularAtZero u ∧
    (∀ x y, ‖x‖ = ‖y‖ → ‖(T x).1‖ = ‖(T y).1‖ → ‖(T x).2‖ = ‖(T y).2‖ → u x = u y) ∧ AlongAE u g ∧
    (∀ p r, 0 < r → Minimizes (ball p r) γ u g ∧
      ∀ v d, Finite (ball p r) γ v d → SameTrace (ball p r) u v g d →
        beta γ * κ * (∫ x in ball p r, ((v x-u x)/‖x‖)^2) ≤
          energy (ball p r) γ v d - energy (ball p r) γ u g)

theorem forgetAlong {T : Split} {γ R κ : ℝ} (h : StrongMinimum T γ R κ) :
    SingularMinimum T γ R κ := by
  obtain ⟨l,u,g,a,b,c,d,e,f,k,m,n,_,z⟩ := h
  exact ⟨l,u,g,a,b,c,d,e,f,k,m,n,z⟩

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem growthN : Growth (normalField L) (normalSource L) 0 := by
  refine ⟨a.normal_meas.1,a.normal_meas.2,?_,a.normal_bound⟩
  have cr : Continuous (radialN L) :=
    (continuous_const.mul (by unfold Y X; fun_prop)).div (normalizer_cont L)
      (fun h => (a.n_pos h).ne')
  have ca : Continuous (angularN L) :=
    (show Continuous (S L) by unfold S; fun_prop).div (normalizer_cont L) (fun h => (a.n_pos h).ne')
  apply Literature.polar_green a.Lpos a.patch.hl 0 (by norm_num) _ _ _
    cr.continuousOn ca.continuousOn a.nDiv_cont.integrableOn_Icc _
    _ _ a.normal_meas.1 a.normal_meas.2
  · intro x _
    simp [normalField,normalSource]
  · intro φ g c k d
    simpa using a.greenN c k d

theorem growthB : Growth (correctionField γ L (f L) (v L))
    (correctionSource γ L (f L) (v L)) 1 := by
  refine ⟨a.correction_meas,a.source_meas,?_,a.correction_bound⟩
  apply Literature.polar_green a.Lpos a.patch.hl 1 le_rfl _ _ _
    a.fields_cont.1 a.fields_cont.2 a.bDiv_int _ _ _ a.correction_meas a.source_meas
  · intro x _
    simp [correctionField,correctionSource]
  · intro φ g c k d
    norm_num
    exact a.greenB c k d

theorem comparison_all (x : E8) {r : ℝ} (pr : 0 < r) :
    let U := ball x r
    let u := candidate blocks γ L (f L)
    let g := gradientField γ L (f L) (v L)
    Minimizes U γ u g ∧
      ∀ V d, Cal.Finite U γ V d → SameTrace U u V g d →
        beta γ * s.enlarge.κ * (∫ y in U, ((V y-u y)/‖y‖)^2) ≤
          energy U γ V d - energy U γ u g := by
  intro U u g
  have h := a.calibration_params
  have e : 2*(m γ-1)=γ := by unfold m; ring
  have t : Cal.Finite U (2*(m γ-1)) u g := by rw [e]; exact a.finite x pr
  have q := ae_restrict_of_ae (s:=U) a.calibration_ae
  have z := minimality measurableSet_ball (Literature.balls x r pr)
    h.mpos h.mmax h.bpos h.kpos a.growthN a.growthB q t
  rw [e] at z
  refine ⟨z,?_⟩
  intro V d hv tr
  have t' : Cal.Finite U (2*(m γ-1)) V d := by rw [e]; exact hv
  have b := Cal.gap measurableSet_ball (Literature.balls x r pr)
    h.mpos h.mmax h.bpos h.kpos a.growthN a.growthB q t t' tr
  rw [e] at b
  exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans b

theorem singular_minimum : StrongMinimum blocks γ s.R0 s.enlarge.κ := by
  have pl := a.Lpos
  have hu := a.patch.hl
  have pf : ∀ θ ∈ Ico 0 L, 0 < f L (L-θ) := fun θ ht =>
    a.family.pos L a.angle _ ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
  have pe := phase_eq blocks pl hu (beta γ) (f:=fun θ => f L (L-θ)) pf
  have rate' := a.rate.trans (mul_le_mul_of_nonneg_left
    (exponents a.small).2.2.2.2.2.2.2 s.pos.le)
  refine ⟨L,candidate blocks γ L (f L),gradientField γ L (f L) (v L),a.angle.1,hu,
    rate',a.candidate_cont,?_,fun x _ ht => homogeneous _ _ _ _ x ht,pe,
    singular blocks pl hu _ pf,?_,?_,fun x _ pr => a.comparison_all x pr⟩
  · intro x
    by_cases hx : x ∈ phase blocks L
    · exact le_of_lt (show x ∈ {y | 0 < candidate blocks γ L (f L) y} from pe.symm ▸ hx)
    · simp [candidate,lift,hx]
  · intro x y hr h1 h2
    simp only [candidate,lift,phase,mem_setOf_eq,Cal.angle,hr,h1,h2]
  · filter_upwards [regular_ae,interface_ae L] with x hx h
    intro c w eq dc
    subst x
    exact a.along dc hx (fun e => h (coord_interface hx e))
end Selected

theorem strong_minimum :
    ∃ δ R κ : ℝ, 0 < δ ∧ 0 < R ∧ 0 < κ ∧
      ∀ γ ∈ Ioo (-2:ℝ) (-2+δ), StrongMinimum blocks γ R κ := by
  obtain ⟨s,w⟩ := selected_exists
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp w
  have k : 0 < s.enlarge.K := by linarith [s.enlarge.hk]
  refine ⟨b-(-2),s.R0,s.enlarge.κ,sub_pos.mpr hb,s.pos,by unfold Sizes.κ; positivity,?_⟩
  rw [add_sub_cancel]
  intro γ hγ
  obtain ⟨L,f,v,a⟩ := h hγ
  exact a.singular_minimum

theorem global_minimum :
    ∃ δ R κ : ℝ, 0 < δ ∧ 0 < R ∧ 0 < κ ∧
      ∀ γ ∈ Ioo (-2:ℝ) (-2+δ), SingularMinimum blocks γ R κ := by
  obtain ⟨δ,R,κ,p,r,k,m⟩ := strong_minimum
  exact ⟨δ,R,κ,p,r,k,fun γ h => forgetAlong (m γ h)⟩
#print axioms global_minimum
