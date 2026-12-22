import Domain
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Cal
open Vertex
variable {U : Set E8} {m : ℝ} {u v : R8} {g d : Vec}

def P (m : ℝ) (u : R8) : R8 := fun x => W (m-1) (u x)
def primitive (m : ℝ) (u : R8) : R8 := fun x => u x*P m u x
def derivative (m : ℝ) (u : R8) (g : Vec) : Vec := fun x => (m*P m u x) • g x

theorem pL2 (hu : Finite U (2*(m-1)) u g) : MemLp (P m u) 2 (vol U) := by
  have h := potential_L2 hu.val_meas hu.pot
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

theorem pmeas (m : ℝ) (hu : Measurable u) : Measurable (P m u) :=
  Measurable.ite (measurableSet_lt measurable_const hu) (hu.pow_const _) measurable_const

theorem pr_int (hu : Finite U (2*(m-1)) u g) :
    Integrable (primitive m u) (vol U) := hu.val_L2.integrable_mul (pL2 hu)

theorem der_int (hu : Finite U (2*(m-1)) u g) :
    Integrable (derivative m u g) (vol U) := by
  have h := ((pL2 hu).integrable_mul hu.grad_L2.norm).const_mul m
  apply h.mono ((measurable_const.mul (pmeas m hu.val_meas)).smul hu.grad_meas).aestronglyMeasurable
  filter_upwards with x
  simp [norm_smul,Real.norm_eq_abs,mul_assoc]

theorem tr_bound {δ z : ℝ} (hm : 0 < m) (hd : 0 < δ) :
    |trunc m δ z| ≤ |z*W (m-1) z| ∧ |slope m δ z| ≤ |m*W (m-1) z| := by
  unfold trunc slope
  split
  · rename_i h
    have hz := hd.trans h
    rw [W,if_pos hz,mul_comm z,← Real.rpow_add_one hz.ne',sub_add_cancel]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hd.le h.le hm.le)),
      abs_of_nonneg (Real.rpow_nonneg hz.le m)]
    exact ⟨sub_le_self _ (Real.rpow_nonneg hd.le _),le_rfl⟩
  · rw [abs_zero]; exact ⟨abs_nonneg _,abs_nonneg _⟩

theorem tr_lim (hm : 0 < m) (z : ℝ) :
    Tendsto (fun δ => trunc m δ z) (𝓝[>] 0) (𝓝 (z*W (m-1) z)) ∧
    Tendsto (fun δ => slope m δ z) (𝓝[>] 0) (𝓝 (m*W (m-1) z)) := by
  by_cases hz : 0 < z
  · rw [W,if_pos hz,mul_comm z,← Real.rpow_add_one hz.ne',sub_add_cancel]
    have lim : Tendsto (fun δ : ℝ => δ ^ m) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hm.ne'] using
        ((Real.continuous_rpow_const hm.le).continuousAt (x:=0)).continuousWithinAt
          (s:=Ioi (0:ℝ)) |>.tendsto
    constructor
    · have h := lim.const_sub (z^m)
      rw [sub_zero] at h
      apply h.congr'
      filter_upwards [Ioo_mem_nhdsGT hz] with δ hδ
      simp [trunc,hδ.2]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hz] with δ hδ
      simp [slope,hδ.2]
  · rw [W,if_neg hz,mul_zero,mul_zero]
    constructor <;> apply tendsto_const_nhds.congr' <;>
      filter_upwards [self_mem_nhdsWithin] with δ hδ
    · exact (if_neg (not_lt.mpr ((le_of_not_gt hz).trans (le_of_lt hδ)))).symm
    · exact (if_neg (not_lt.mpr ((le_of_not_gt hz).trans (le_of_lt hδ)))).symm

def test (φ : R8) (e : E8) (u : R8) (g : Vec) (x : E8) :=
  u x * fderiv ℝ φ x e + φ x * ⟪g x,e⟫

theorem weak_iff (hU : MeasurableSet U) (u : R8) (g : Vec) :
    Weak univ (U.indicator u) (U.indicator g) ↔
    ∀ φ : R8, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ e : E8, (∫ x in U, u x * fderiv ℝ φ x e) = -(∫ x in U, φ x * ⟪g x,e⟫) := by
  have eq (φ : R8) (e : E8) :
      (fun x => U.indicator u x * fderiv ℝ φ x e) = U.indicator (fun x => u x * fderiv ℝ φ x e) ∧
      (fun x => φ x * ⟪U.indicator g x,e⟫) = U.indicator (fun x => φ x * ⟪g x,e⟫) := by
    constructor <;> funext x <;> by_cases hx : x ∈ U <;> simp [hx]
  constructor
  · intro h φ c k e
    have h' := h φ c k (subset_univ _) e
    rwa [setIntegral_univ,setIntegral_univ,(eq φ e).1,(eq φ e).2,
      integral_indicator hU,integral_indicator hU] at h'
  · intro h φ c k _ e
    rw [setIntegral_univ,setIntegral_univ,(eq φ e).1,(eq φ e).2,
      integral_indicator hU,integral_indicator hU]
    exact h φ c k e
end Cone.Cal
