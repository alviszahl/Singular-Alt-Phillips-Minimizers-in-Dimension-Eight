import Weak
open MeasureTheory Filter Set Real Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular

theorem energy_shift {L : ℝ} (u v : Pair (arc L)) (lam t : ℝ) :
    Q lam (u+t • v) = Q lam u + 2*t*(⟪u.2,v.2⟫ - lam*⟪u.1,v.1⟫) + t^2*Q lam v := by
  simp only [Q,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,norm_add_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem cost_decreases {L γ : ℝ} (hg : γ < 0) {u v : Pair (arc L)}
    (fu : cost γ u.1 ≠ ⊤) (hv : 0 ≤ᵐ[arc L] ⇑v.1) {t : ℝ} (ht : 0 ≤ t) :
    cost γ (u+t • v).1 ≤ cost γ u.1 := by
  apply lintegral_mono_ae
  filter_upwards [Lp.coeFn_add u.1 (t • v.1),Lp.coeFn_smul t v.1,positivity_ae hg fu,hv]
    with x ha hs hx hy
  change V γ ((u.1 + t • v.1) x) ≤ V γ (u.1 x)
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  have hm : u.1 x ≤ u.1 x + t * v.1 x := le_add_of_nonneg_right (mul_nonneg ht hy)
  rw [V,V,ENNReal.ofReal_rpow_of_pos (hx.trans_le hm),ENNReal.ofReal_rpow_of_pos hx]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx hm hg.le)

/-- One-sided weak inequality for the quadratic part. Since increasing
the profile decreases the potential, the quadratic first variation is
nonnegative for every nonnegative admissible direction. -/
theorem superharmonic {L γ lam : ℝ} (hg : γ < 0) {u : Pair (arc L)}
    (gu : u ∈ space L) (fu : cost γ u.1 ≠ ⊤)
    (opt : ∀ y ∈ space L, cost γ y.1 ≠ ⊤ → J lam γ u ≤ J lam γ y)
    (v : Pair (arc L)) (gv : v ∈ space L) (hv : 0 ≤ᵐ[arc L] ⇑v.1) :
    lam*⟪u.1,v.1⟫ ≤ ⟪u.2,v.2⟫ := by
  let A := ⟪u.2,v.2⟫ - lam*⟪u.1,v.1⟫
  have h (t : ℝ) (ht : 0 < t) : 0 ≤ 2*A+t*Q lam v := by
    have e := cost_decreases (u:=u) (v:=v) hg fu hv ht.le
    have f := ne_top_of_le_ne_top fu e
    have c := (ENNReal.toReal_le_toReal f fu).mpr e
    have o := opt _ ((space L).add_mem gu ((space L).smul_mem t gv)) f
    unfold J at o
    rw [energy_shift] at o
    apply nonneg_of_mul_nonneg_right _ ht
    unfold A
    linarith only [c,o]
  have lim : Tendsto (fun t : ℝ => 2*A+t*Q lam v) (𝓝[>] 0) (𝓝 (2*A)) := by
    have c : Continuous (fun t : ℝ => 2*A+t*Q lam v) := by fun_prop
    simpa using (c.continuousAt (x:=0)).continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  have a := ge_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht)
  unfold A at a
  linarith
end Cone.Angular
#print axioms Cone.Angular.superharmonic

namespace Cone.Angular
theorem scaling_identity {L γ lam : ℝ} (hg : γ < 0) {u : Pair (arc L)}
    (gu : u ∈ space L) (fu : cost γ u.1 ≠ ⊤)
    (opt : ∀ y ∈ space L, cost γ y.1 ≠ ⊤ → J lam γ u ≤ J lam γ y) :
    2 * Q lam u = -γ * (cost γ u.1).toReal := by
  let F := fun t : ℝ => t^2*Q lam u + t^γ*(cost γ u.1).toReal
  have localmin : IsLocalMin F 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with t ht
    have e : cost γ (t • u).1 = ENNReal.ofReal (t^γ) * cost γ u.1 := by
      unfold cost
      rw [← lintegral_const_mul _ (vm γ _)]
      apply lintegral_congr_ae
      filter_upwards [Lp.coeFn_smul t u.1,positivity_ae hg fu] with x hs hx
      change V γ ((t • u.1) x) = _
      rw [hs,Pi.smul_apply,smul_eq_mul,V,V,ENNReal.ofReal_rpow_of_pos (mul_pos ht hx),
        Real.mul_rpow ht.le hx.le,ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ENNReal.ofReal_rpow_of_pos hx]
    have f : cost γ (t • u).1 ≠ ⊤ := by rw [e]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fu
    have a := opt _ ((space L).smul_mem t gu) f
    unfold J at a
    rw [e,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)] at a
    change F 1 ≤ F t
    simp only [F,Real.one_rpow,one_pow,one_mul]
    have q : Q lam (t • u) = t^2*Q lam u := by
      simp only [Q,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      ring
    rw [q] at a
    exact a
  have d : HasDerivAt F (2*Q lam u+γ*(cost γ u.1).toReal) 1 := by
    have a := (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (Q lam u)).add
      ((Real.hasDerivAt_rpow_const (x:=1) (p:=γ) (.inl one_ne_zero)).mul_const (cost γ u.1).toReal)
    simpa [F] using a
  linarith [localmin.hasDerivAt_eq_zero d]
end Cone.Angular
#print axioms Cone.Angular.scaling_identity

namespace Cone.Angular
open Cone.Coercive

/-- Fixed-angle result with no profile inputs. -/
theorem profile_exists {γ L : ℝ} (hg : -2 < γ) (hu : γ < -4/3)
    (h : L ∈ Icc (π/4) (π/4+1/40)) :
    let β := 2/(2-γ)
    let lam := β*(β+6)
    ∃ u : Pair (arc L), u ∈ space L ∧ cost γ u.1 ≠ ⊤ ∧
      (∀ᵐ x ∂arc L, 0 < u.1 x) ∧
      (∀ v ∈ space L, cost γ v.1 ≠ ⊤ →
        J lam γ u + (1/10)*‖u-v‖^2 ≤ J lam γ v) ∧
      2 * Q lam u = -γ * (cost γ u.1).toReal ∧
      (∀ v ∈ space L, 0 ≤ᵐ[arc L] ⇑v.1 → lam*⟪u.1,v.1⟫ ≤ ⟪u.2,v.2⟫) ∧
      (∀ g r : ℝ → ℝ, MemLp g 2 (arc L) → MemLp r 2 (arc L) →
        ContinuousOn (fun x => p x*g x) (Icc 0 L) →
        (∀ x ∈ Ioo 0 L, HasDerivAt (fun t => p t*g t) (p x*r x) x) →
        (∫ x in (0:ℝ)..L, p x*r x*u.1 x) + (∫ x in (0:ℝ)..L, p x*g x*u.2 x) = 0) := by
  intro β lam
  obtain ⟨u,gu,fu,pos,gap⟩ := angular_interval hg hu h
  have opt : ∀ v ∈ space L, cost γ v.1 ≠ ⊤ → J lam γ u ≤ J lam γ v :=
    fun v gv fv => (le_add_of_nonneg_right (by positivity)).trans (gap v gv fv)
  have neg : γ < 0 := by linarith
  refine ⟨u,gu,fu,pos,gap,scaling_identity neg gu fu opt,superharmonic neg gu fu opt,?_⟩
  have hl : 0 < L := by linarith [h.1,Real.pi_pos]
  have hp : 1 ≤ π/2 := by
    have a := Real.abs_sin_le_abs (x:=π/2)
    rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at a
    exact a
  have hL : L < π/2 := by linarith [h.2]
  have hc : -1/20 ≤ cos (2*L) := by
    have a := Real.abs_cos_sub_cos_le (2*L) (π/2)
    rw [cos_pi_div_two,sub_zero,abs_of_nonneg (by linarith [h.1] : 0 ≤ 2*L-π/2)] at a
    linarith [(abs_le.mp a).1,h.2]
  exact fun _ _ => weak_derivative hl hL hc gu
end Cone.Angular
#print axioms Cone.Angular.profile_exists
