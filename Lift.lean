import Polar
import Singularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open scoped Classical
open Set Filter Topology Real
noncomputable section
namespace Cone.Cal
abbrev Split := E8 ≃L[ℝ] Pair
def phase (T : Split) (L : ℝ) := {x | ‖(T x).2‖ < tan L * ‖(T x).1‖}
def angle (T : Split) (x : E8) := arctan (‖(T x).2‖/‖(T x).1‖)
def lift (T : Split) (L b : ℝ) (f : ℝ → ℝ) : R8 :=
  fun x => if x ∈ phase T L then ‖x‖^b*f (angle T x) else 0

def SingularAtZero (u : R8) : Prop :=
  (0:E8) ∈ frontier {x | 0 < u x} ∧
    ∀ (φ : R8) (A : E8 →L[ℝ] ℝ), HasFDerivAt φ A 0 →
    (∀ᶠ x in 𝓝 (0:E8), x ∈ frontier {y | 0 < u y} → φ x=0) → A=0

theorem homogeneous (T : Split) (L b : ℝ) (f : ℝ → ℝ) (x : E8) {t : ℝ}
    (ht : 0 < t) : lift T L b f (t • x) = t^b * lift T L b f x := by
  have e : t • x ∈ phase T L ↔ x ∈ phase T L := by
    simp only [phase,mem_setOf_eq,map_smul,Prod.smul_fst,Prod.smul_snd,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht]
    rw [mul_left_comm (tan L),mul_lt_mul_iff_right₀ ht]
  have a : angle T (t • x) = angle T x := by
    simp only [angle,map_smul,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,mul_div_mul_left _ _ ht.ne']
  unfold lift
  rw [if_congr e rfl rfl]
  split
  · rw [a,norm_smul,Real.norm_eq_abs,abs_of_pos ht,Real.mul_rpow ht.le (norm_nonneg _),mul_assoc]
  · rw [mul_zero]

theorem phase_eq (T : Split) {L : ℝ} (h : 0 < L) (h' : L < π/2)
    (b : ℝ) {f : ℝ → ℝ} (hf : ∀ θ ∈ Ico 0 L, 0 < f θ) :
    {x | 0 < lift T L b f x} = phase T L := by
  ext x
  by_cases hx : x ∈ phase T L
  · have hs : ‖(T x).2‖ < tan L * ‖(T x).1‖ := hx
    have hr : 0 < ‖(T x).1‖ := by
      by_contra! hn
      rw [le_antisymm hn (norm_nonneg _),mul_zero] at hs
      exact (norm_nonneg _).not_gt hs
    have hn : x ≠ 0 := by intro e; simp [e] at hr
    have ha : angle T x ∈ Ico 0 L := by
      refine ⟨arctan_nonneg.mpr (div_nonneg (norm_nonneg _) hr.le),?_⟩
      have d := arctan_strictMono ((div_lt_iff₀ hr).mpr hs)
      rw [arctan_tan (by linarith [pi_pos] : -(π/2)<L) h'] at d
      exact d
    simp only [mem_setOf_eq,lift,if_pos hx]
    exact iff_of_true (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _) (hf _ ha)) hx
  · simp [lift,hx]

theorem boundary (T : Split) {L : ℝ} (ht : 0 < tan L) {p : Pair}
    (eq : ‖p.2‖=tan L*‖p.1‖) : T.symm p ∈ frontier (phase T L) := by
  rw [frontier]
  refine ⟨?_,fun h => ?_⟩
  · by_cases h : p.1=0
    · have z : p = 0 := Prod.ext h (norm_eq_zero.mp (by simp [eq,h]))
      obtain ⟨v,hv⟩ := exists_ne (0:Four)
      have lim : Tendsto (fun t : ℝ => T.symm (t • v,0)) (𝓝[>] 0) (𝓝 (T.symm p)) := by
        rw [z]
        have c : Continuous (fun t : ℝ => T.symm (t • v,0)) := by fun_prop
        simpa [show ((0,0) : Pair) = 0 from rfl] using (c.continuousAt (x:=0)).continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
      apply mem_closure_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with t ht'
      have tp : 0 < t := ht'
      simp only [phase,mem_setOf_eq,ContinuousLinearEquiv.apply_symm_apply,norm_zero,
        norm_smul,Real.norm_eq_abs,abs_of_pos tp]
      exact mul_pos ht (mul_pos tp (norm_pos_iff.mpr hv))
    · have lim : Tendsto (fun t : ℝ => T.symm ((1+t) • p.1,p.2)) (𝓝[>] 0) (𝓝 (T.symm p)) := by
        have c : Continuous (fun t : ℝ => T.symm ((1+t) • p.1,p.2)) := by fun_prop
        simpa using (c.continuousAt (x:=0)).continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
      apply mem_closure_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with t ht'
      have tp : 0 < t := ht'
      simp only [phase,mem_setOf_eq,ContinuousLinearEquiv.apply_symm_apply,eq,norm_smul,
        Real.norm_eq_abs,abs_of_pos (by linarith : 0<1+t)]
      exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (norm_pos_iff.mpr h) (by linarith)) ht
  · have hp := interior_subset h
    simp [phase,eq] at hp

theorem singular (T : Split) {L : ℝ} (h : 0 < L) (h' : L < π/2)
    (b : ℝ) {f : ℝ → ℝ} (hf : ∀ θ ∈ Ico 0 L, 0 < f θ) :
    SingularAtZero (lift T L b f) := by
  unfold SingularAtZero
  rw [phase_eq T h h' b hf]
  have ht := tan_pos_of_pos_of_lt_pi_div_two h h'
  refine ⟨by simpa using boundary T (p:=0) ht (by simp),?_⟩
  intro φ A der tr
  have d : HasFDerivAt (φ ∘ T.symm) (A.comp T.symm.toContinuousLinearMap) 0 :=
    (show HasFDerivAt φ A (T.symm 0) by simpa using der).comp 0 T.symm.hasFDerivAt
  have lim : Tendsto T.symm (𝓝 0) (𝓝 0) := by simpa using T.symm.continuous.tendsto 0
  have e := singular_vertex ht d (by
    filter_upwards [lim.eventually tr] with p hp
    exact fun he => hp (boundary T ht he))
  apply ContinuousLinearMap.ext
  intro x
  simpa using DFunLike.congr_fun e (T x)
end Cone.Cal
#print axioms Cone.Cal.homogeneous
#print axioms Cone.Cal.singular
