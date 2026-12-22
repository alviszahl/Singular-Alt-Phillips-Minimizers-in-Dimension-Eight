import Supply
open Real Set MeasureTheory Filter Topology Metric
noncomputable section
namespace Cone.Window
open Cal Rational

def candidate (T : Split) (γ L : ℝ) (f : ℝ → ℝ) :=
  lift T L (beta γ) (fun θ => f (L-θ))

/-- Standard scalar Sobolev inputs for balls. -/
def SobolevOnBalls := ∀ (p : E8) (r : ℝ), 0 < r → SobolevFacts (ball p r)

/-- Weak gradient, divergence identities and pointwise estimates for the chosen profile. -/
def Realized (T : Split) (s : Sizes) (γ L : ℝ) (f v : ℝ → ℝ) : Prop :=
  let u := candidate T γ L f
  Continuous u ∧ ∃ (g N B : Vec) (A C : R8), Growth N A 0 ∧ Growth B C 1 ∧
    (∀ p r, 0 < r → Finite (ball p r) γ u g) ∧
    (∀ᵐ q ∂(volume : Measure E8), ∃ n : ℝ,
      Link (Forward s γ L f v) (beta γ) (m γ) (cos (2*L)) (amp γ L) s.K ‖q‖
        (cos (2*angle T q)) n (A q) (C q) (u q) (N q) (B q) (g q))

/-- No existence of a root is required from the family. -/
def Available (T : Split) (s : Sizes) (γ : ℝ) : Prop :=
  ∃ f v, Family s γ f v ∧
    ∀ L ∈ Icc (π/4) s.upper, endpoint s γ f v L = 0 →
      L-π/4 ≤ s.R0*eps γ → Realized T s γ L (f L) (v L)

/-- The output quantifies over all positive radii and all finite-energy
nonnegative competitors with the same trace. -/
def SingularMinimum (T : Split) (γ R κ : ℝ) : Prop :=
  ∃ (L : ℝ) (u : R8) (g : Vec), π/4 ≤ L ∧ L < π/2 ∧ L-π/4 ≤ R*(γ+2) ∧
    Continuous u ∧ (∀ x, 0 ≤ u x) ∧
    (∀ x t, 0 < t → u (t • x) = t^(beta γ)*u x) ∧
    {x | 0 < u x} = phase T L ∧ SingularAtZero u ∧
    (∀ x y, ‖x‖ = ‖y‖ → ‖(T x).1‖ = ‖(T y).1‖ → ‖(T x).2‖ = ‖(T y).2‖ → u x = u y) ∧
    (∀ p r, 0 < r → Minimizes (ball p r) γ u g ∧
      ∀ v d, Finite (ball p r) γ v d → SameTrace (ball p r) u v g d →
        beta γ * κ * (∫ x in ball p r, ((v x-u x)/‖x‖)^2) ≤
          energy (ball p r) γ v d - energy (ball p r) γ u g)

theorem reduction {T : Split} {s : Sizes} {γ : ℝ} (facts : SobolevOnBalls)
    (w : Small s γ) (inputs : Available T s γ) : SingularMinimum T γ s.R0 s.κ := by
  obtain ⟨f,v,a,ready⟩ := inputs
  obtain ⟨L,hL,z,hs,hr⟩ := choose w a
  have h := params w hL hs hr
  obtain ⟨cu,g,N,B,A,C,gn,gb,fin,data⟩ := ready L hL z hr
  have hp : 0 < L := by linarith [hL.1,pi_pos]
  have hu := hL.2.trans_lt s.endangle
  have pf : ∀ θ ∈ Ico 0 L, 0 < f L (L-θ) := fun θ ht =>
    a.pos L hL _ ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
  have phaseId := phase_eq T hp hu (beta γ) (f:=fun θ => f L (L-θ)) pf
  have rate' := hr.trans (mul_le_mul_of_nonneg_left (exponents w).2.2.2.2.2.2.2 s.pos.le)
  refine ⟨L,candidate T γ L (f L),g,hL.1,hu,rate',cu,?_,
    fun x _ ht => homogeneous _ _ _ _ x ht,phaseId,singular T hp hu _ pf,?_,?_⟩
  · intro x
    by_cases hx : x ∈ phase T L
    · exact le_of_lt (show x ∈ {y | 0 < candidate T γ L (f L) y} from phaseId.symm ▸ hx)
    · simp [candidate,lift,hx]
  · intro x y hr' h1 h2
    simp only [candidate,lift,phase,mem_setOf_eq,angle,hr',h1,h2]
  · intro p r rp
    have hcal : ∀ᵐ x ∂vol (ball p r), Calibrates (beta γ) (m γ) (s.κ/‖x‖^2)
        (A x) (C x) (candidate T γ L (f L) x) (N x) (B x) (g x) := by
      apply ae_restrict_of_ae
      filter_upwards [data] with x hx
      obtain ⟨n,link⟩ := hx
      exact calibrate h (toPolar h s.hk s.hk (supply w a hL z) link)
    have e : 2*(m γ-1)=γ := by unfold m; ring
    have b := fin p r rp
    have f2 : Finite (ball p r) (2*(m γ-1)) (candidate T γ L (f L)) g := by rw [e]; exact b
    have res := minimality measurableSet_ball (facts p r rp) h.mpos h.mmax h.bpos h.kpos gn gb hcal f2
    rw [e] at res
    refine ⟨res,?_⟩
    intro V d hv tr
    have hv2 : Finite (ball p r) (2*(m γ-1)) V d := by rw [e]; exact hv
    have q := Cal.gap measurableSet_ball (facts p r rp) h.mpos h.mmax h.bpos h.kpos gn gb hcal f2 hv2 tr
    rw [e] at q
    exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans q

theorem near_minus_two {T : Split} {s : Sizes} (facts : SobolevOnBalls)
    (inputs : ∀ᶠ γ in 𝓝[>] (-2:ℝ), Available T s γ) :
    ∃ δ R κ : ℝ, 0 < δ ∧ 0 < R ∧ 0 < κ ∧
      ∀ γ ∈ Ioo (-2:ℝ) (-2+δ), SingularMinimum T γ R κ := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((eventually_small s).and inputs)
  have k0 : 0 < s.K := by linarith [s.hk]
  refine ⟨b-(-2),s.R0,s.κ,sub_pos.mpr hb,s.pos,by unfold Sizes.κ; positivity,?_⟩
  rw [add_sub_cancel]
  intro γ hγ
  exact reduction facts (h hγ).1 (h hγ).2
end Cone.Window
#print axioms Cone.Window.reduction
#print axioms Cone.Window.near_minus_two
