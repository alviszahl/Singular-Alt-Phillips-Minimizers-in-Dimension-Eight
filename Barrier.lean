import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Set Filter Real
open scoped Topology
namespace Cone.Barrier
noncomputable section

def base : ℝ × ℝ := (1/2, π/4)
def B (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  let ψ := cos (2*t) - cos (2*p.2)
  p.1*(1-p.1)*(-2*sin (2*t))^2 + 16*p.1*ψ*cos (2*t) -
    p.1*(p.1+6)*ψ^2

theorem cB : Continuous (fun q : (ℝ × ℝ) × ℝ => B q.1 q.2) := by
  unfold B
  fun_prop

theorem baseValue (t : ℝ) :
    B base t = 1 + 15/4 * (cos (2*t))^2 := by
  unfold B base
  dsimp
  rw [show (2:ℝ)*(π/4)=π/2 by ring, cos_pi_div_two]
  nlinarith [sin_sq_add_cos_sq (2*t)]

def arc := Icc (0 : ℝ) (π/2)
theorem uniform {a b : ℝ} (ha : a < 1) (hb : 19/4 < b) :
    ∀ᶠ p in 𝓝 base, ∀ t ∈ arc, B p t ∈ Ioo a b := by
  apply IsCompact.eventually_forall_of_forall_eventually (K := arc) isCompact_Icc
  intro t _
  apply (cB.tendsto (base,t)).eventually
  apply Ioo_mem_nhds
  · change a < B base t
    rw [baseValue]
    nlinarith [sq_nonneg (cos (2*t))]
  · change B base t < b
    rw [baseValue]
    nlinarith [sin_sq_add_cos_sq (2*t), sq_nonneg (sin (2*t))]

-- The varying interval [0,L] can be replaced by the full arc in the
-- upper barrier. The minimum over this larger set has the same limit.
def low (p : ℝ × ℝ) := sInf (B p '' arc)

theorem attained (p : ℝ × ℝ) : ∃ t ∈ arc, low p = B p t ∧ ∀ x ∈ arc, B p t ≤ B p x := by
  have c : Continuous (B p) := cB.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ π/2 by linarith [pi_pos])) c.continuousOn
  refine ⟨t,ht,le_antisymm ?_ ?_,fun x hx => hm hx⟩
  · exact csInf_le (show BddBelow (B p '' arc) from
      (isCompact_Icc.image c).bddBelow) (mem_image_of_mem _ ht)
  · apply le_csInf ⟨_, mem_image_of_mem _ ht⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hm hx

theorem low_limit : Tendsto low (𝓝 base) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [uniform ha (show (19:ℝ)/4 < 5 by norm_num)] with p hp
    obtain ⟨t,ht,he,_⟩ := attained p
    rw [he]
    exact (hp t ht).1
  · have h : B base (π/4) < b := by
      rw [baseValue,show (2:ℝ)*(π/4)=π/2 by ring, cos_pi_div_two]
      linarith
    have c : Continuous (fun p => B p (π/4)) := cB.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(c.tendsto base).eventually (gt_mem_nhds h)] with p hp
    obtain ⟨t,_,he,hm⟩ := attained p
    rw [he]
    exact lt_of_le_of_lt (hm (π/4) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩) hp

theorem amplitude :
    Tendsto (fun p : ℝ × ℝ => ((p.1⁻¹-1)/low p) ^ (p.1/2)) (𝓝 base) (𝓝 1) := by
  have c : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 base) (𝓝 (1/2 : ℝ)) :=
    continuous_fst.tendsto base
  have a := ((c.inv₀ (by norm_num)).sub (tendsto_const_nhds (x := (1:ℝ)))).div low_limit (by norm_num)
  have ee := a.rpow (c.div_const 2) (Or.inl (by norm_num))
  norm_num at ee
  exact ee

theorem eigen (L t : ℝ) (hs : sin t ≠ 0) (hc : cos t ≠ 0) :
    HasDerivAt (fun x => cos (2*x) - cos (2*L)) (-2*sin (2*t)) t ∧
    HasDerivAt (fun x => -2*sin (2*x)) (-4*cos (2*t)) t ∧
    -4*cos (2*t) + 3*(cos t/sin t - sin t/cos t)*(-2*sin (2*t)) =
      -16*cos (2*t) := by
  have h : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  refine ⟨?_, ?_, ?_⟩
  · convert h.cos.sub_const (cos (2*L)) using 1
    ring
  · convert h.sin.const_mul (-2) using 1
    ring
  · rw [sin_two_mul, cos_two_mul']
    field_simp
    ring

def psi (L t : ℝ) := cos (2*t) - cos (2*L)
def test (L β A t : ℝ) := A * (psi L t)^β
def testD (L β A t : ℝ) := A * ((-2*sin (2*t))*β*(psi L t)^(β-1))

theorem testEq (L t β A : ℝ) (hs : sin t ≠ 0) (hc : cos t ≠ 0)
    (h : 0 < psi L t) :
    HasDerivAt (test L β A) (testD L β A t) t ∧
    -deriv (testD L β A) t - 3*(cos t/sin t-sin t/cos t)*testD L β A t -
      β*(β+6)*test L β A t = A*(psi L t)^(β-2)*B (β,L) t := by
  obtain ⟨hd,he,hf⟩ := eigen L t hs hc
  change HasDerivAt (psi L) _ t at hd
  refine ⟨(hd.rpow_const (Or.inl h.ne')).const_mul A,?_⟩
  have hp := hd.rpow_const (p := β-1) (Or.inl h.ne')
  have hpp := (((he.mul_const β).mul hp).const_mul A).deriv
  simp only [Pi.mul_apply] at hpp
  unfold testD test
  rw [hpp,show β-1-1=β-2 by ring,
      show (psi L t)^(β-1) = (psi L t)^(β-2) * psi L t by
        rw [← Real.rpow_add_one h.ne']; ring_nf,
      show (psi L t)^β = (psi L t)^(β-2)*(psi L t)^2 by
        rw [← Real.rpow_natCast, ← Real.rpow_add h]; norm_num ]
  unfold B
  change _ = A * _ * (β*(1-β)*(-2*sin (2*t))^2 + 16*β*psi L t*cos (2*t) -
    β*(β+6)*psi L t^2)
  linear_combination -A * β * (psi L t)^(β-2) * psi L t * hf

#print axioms testEq
#print axioms eigen
#print axioms uniform
#print axioms low_limit
#print axioms amplitude
end
end Cone.Barrier
