import MonotoneProfile
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Filter Set Real Topology Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular

theorem potential_derivative {L γ m C : ℝ} (hg : γ < 0) (hm : 0 < m) (hC : 0 < C)
    (u v : L2 (arc L)) (fu : cost γ u ≠ ⊤)
    (hv : ∀ᵐ x ∂arc L, |v x| ≤ C ∧ (v x ≠ 0 → m ≤ u x)) :
    (∀ᶠ t : ℝ in 𝓝 0, cost γ (u+t • v) ≠ ⊤) ∧
    Integrable (fun x => v x * γ * u x ^ (γ-1)) (arc L) ∧
    HasDerivAt (fun t : ℝ => (cost γ (u+t • v)).toReal)
      (∫ x, v x * γ * u x ^ (γ-1) ∂arc L) 0 := by
  letI := arc_finite L
  let ε := m/2/C
  have he : 0 < ε := by unfold ε; positivity
  let F := fun t x : ℝ => (u x + t*v x)^γ
  let D := fun t x : ℝ => v x * γ * (u x + t*v x)^(γ-1)
  have mu := (Lp.stronglyMeasurable u).measurable
  have mv := (Lp.stronglyMeasurable v).measurable
  have h : ∀ᵐ x ∂arc L, ∀ t ∈ ball (0:ℝ) ε,
      u x/2 ≤ u x + t*v x ∧ 0 < u x + t*v x ∧
      (v x ≠ 0 → m/2 ≤ u x + t*v x) := by
    filter_upwards [hv,positivity_ae hg fu] with x hx px
    intro t ht
    by_cases z : v x = 0
    · simp [z,px,px.le]
    rw [mem_ball,Real.dist_eq,sub_zero] at ht
    have a := (lt_div_iff₀ hC).mp ht
    have b : |t*v x| < m/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hx.1 (abs_nonneg t)).trans_lt a
    have c := (abs_lt.mp b).1
    have d := hx.2 z
    exact ⟨by linarith,by linarith,fun _ => by linarith⟩
  have e (t : ℝ) (ht : t ∈ ball (0:ℝ) ε) :
      cost γ (u+t • v) ≠ ⊤ ∧ (cost γ (u+t • v)).toReal = ∫ x, F t x ∂arc L := by
    have eq : (fun x => V γ ((u+t • v) x)) =ᵐ[arc L] fun x => ENNReal.ofReal (F t x) := by
      filter_upwards [h,Lp.coeFn_add u (t • v),Lp.coeFn_smul t v] with x hx ha hb
      rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul]
      exact ENNReal.ofReal_rpow_of_pos (hx t ht).2.1
    rw [cost,lintegral_congr_ae eq]
    constructor
    · have bound : (∫⁻ x, ENNReal.ofReal (F t x) ∂arc L) ≤
          ENNReal.ofReal (((2:ℝ)⁻¹)^γ) * cost γ u := by
        rw [cost,← lintegral_const_mul _ (vm γ u)]
        apply lintegral_mono_ae
        filter_upwards [h,positivity_ae hg fu] with x hx px
        rw [V,ENNReal.ofReal_rpow_of_pos px,← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow (by norm_num) px.le]
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(hx t ht).1]) hg.le
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fu) bound
    · symm
      apply integral_eq_lintegral_of_nonneg_ae
      · filter_upwards [h] with x hx using Real.rpow_nonneg (hx t ht).2.1.le _
      · exact ((mu.add (measurable_const.mul mv)).pow_const γ).aestronglyMeasurable
  have i : Integrable (F 0) (arc L) := by
    apply (integrable_toReal_of_lintegral_ne_top (vm γ u).aemeasurable fu).congr
    filter_upwards [positivity_ae hg fu] with x hx
    simp [F,V,ENNReal.ofReal_rpow_of_pos hx,Real.rpow_nonneg hx.le γ]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=fun _ => C * |γ| * (m/2)^(γ-1)) he
    (Eventually.of_forall fun t => by exact ((mu.add (measurable_const.mul mv)).pow_const γ).aestronglyMeasurable) i
    (by unfold D; fun_prop) (by
      filter_upwards [h,hv] with x hx hvx
      intro t ht
      unfold D
      by_cases z : v x = 0
      · rw [z,zero_mul,zero_mul,norm_zero]; positivity
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (hx t ht).2.1 _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hvx.1 (abs_nonneg γ))
        (Real.rpow_le_rpow_of_nonpos (by positivity) ((hx t ht).2.2 z) (by linarith))
        (Real.rpow_nonneg (hx t ht).2.1.le _) (by positivity)) (integrable_const _) (by
      filter_upwards [h] with x hx
      intro t ht
      exact (((hasDerivAt_id' t).mul_const (v x)).const_add (u x)).rpow_const
        (.inl (hx t ht).2.1.ne') |>.congr_deriv (by simp [D]))
  have ev : ∀ᶠ t : ℝ in 𝓝 0, cost γ (u+t • v) ≠ ⊤ ∧
      (cost γ (u+t • v)).toReal = ∫ x, F t x ∂arc L := by
    filter_upwards [ball_mem_nhds (0:ℝ) he] with t ht using e t ht
  refine ⟨ev.mono fun _ a => a.1,?_,?_⟩
  · simpa [D] using hd.1
  · simpa [D] using hd.2.congr_of_eventuallyEq (show
      (fun t : ℝ => (cost γ (u+t • v)).toReal) =ᶠ[𝓝 0]
      (fun t => ∫ x, F t x ∂arc L) from ev.mono fun _ a => a.2)

theorem weak_euler {L γ lam m C : ℝ} (hg : γ < 0) (hm : 0 < m) (hC : 0 < C)
    {u v : Pair (arc L)} (gu : u ∈ space L) (fu : cost γ u.1 ≠ ⊤)
    (opt : ∀ y ∈ space L, cost γ y.1 ≠ ⊤ → J lam γ u ≤ J lam γ y)
    (gv : v ∈ space L)
    (hv : ∀ᵐ x ∂arc L, |v.1 x| ≤ C ∧ (v.1 x ≠ 0 → m ≤ u.1 x)) :
    ⟪u.2,v.2⟫ = ∫ x, v.1 x * (lam * u.1 x - γ/2 * u.1 x ^ (γ-1)) ∂arc L := by
  obtain ⟨ev,i,d⟩ := potential_derivative hg hm hC _ _ fu hv
  let A := ⟪u.2,v.2⟫ - lam*⟪u.1,v.1⟫
  have q : HasDerivAt (fun t : ℝ => Q lam (u+t • v)) (2*A) 0 := by
    simp_rw [energy_shift]
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const A).const_add
      (Q lam u)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (Q lam v)) using 1
    norm_num
  have o : IsLocalMin (fun t : ℝ => Q lam (u+t • v) + (cost γ (u.1+t • v.1)).toReal) 0 := by
    filter_upwards [ev] with t ht
    simpa only [zero_smul,add_zero] using opt _ ((space L).add_mem gu ((space L).smul_mem t gv)) ht
  have z := o.hasDerivAt_eq_zero (q.add d)
  unfold A at z
  rw [L2.inner_def u.1 v.1] at z
  have j : Integrable (fun x => ⟪u.1 x,v.1 x⟫) (arc L) := by
    simpa using (Lp.memLp v.1).integrable_mul (Lp.memLp u.1)
  have a := integral_sub (j.const_mul lam) (i.div_const 2)
  rw [integral_const_mul, integral_div] at a
  refine Eq.trans (b:=∫ x, lam * ⟪u.1 x,v.1 x⟫ - v.1 x * γ * u.1 x ^ (γ-1) / 2 ∂arc L)
    (by rw [a]; linarith) ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp; ring

#print axioms weak_euler
