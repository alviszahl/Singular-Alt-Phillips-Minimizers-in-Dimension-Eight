import Link
import Selection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Rational RealAnalysis

def beta (γ : ℝ) := 2/(2-γ)
def m (γ : ℝ) := 1+γ/2
def eps (γ : ℝ) := beta γ*m γ
def amp (γ L : ℝ) := -6*cos (2*L)/(eps γ*(1-cos (2*L)^2))
def rate (K c η : ℝ) := (K+2*(K*K)*η)/(24*(c*η))
def limitP (K c η : ℝ) := 24*rate K c η

structure Sizes where
  K : ℝ
  c : ℝ
  η : ℝ
  upper : ℝ
  hk : 1 ≤ K
  hc : 0 < c
  heta : 0 < η
  unit : η ≤ 1
  axis : η < π/4
  right : π/4 < upper
  endangle : upper < π/2

namespace Sizes
def R0 (s : Sizes) := rate s.K s.c s.η
def P0 (s : Sizes) := 24*s.R0
def κ (s : Sizes) := 1/(96*s.K)
theorem pos (s : Sizes) : 0 < s.R0 := by
  have k : 0 < s.K := by linarith [s.hk]
  have c := s.hc
  have e := s.heta
  unfold R0 rate
  positivity
end Sizes

structure Small (s : Sizes) (γ : ℝ) : Prop where
  low : -2 < γ
  high : γ < -4/3
  angle : s.R0*eps γ < s.upper-π/4
  near : s.R0*eps γ < 1/20
  plus : eps γ*Mbound s.K s.K s.P0 ≤ 1/32
  minus : eps γ*(5+s.P0*(2+s.P0)) ≤ 1/32

theorem eventually_small (s : Sizes) : ∀ᶠ γ in 𝓝[>] (-2:ℝ), Small s γ := by
  have cv : ContinuousAt eps (-2) := by unfold eps beta m; fun_prop (disch := norm_num)
  have lim : Tendsto eps (𝓝[>] (-2:ℝ)) (𝓝 0) := by
    have e : eps (-2) = 0 := by norm_num [eps,m,beta]
    rw [← e]
    exact cv.continuousWithinAt.tendsto
  have l : Tendsto (fun γ => s.R0*eps γ) (𝓝[>] (-2:ℝ)) (𝓝 0) := by
    simpa using lim.const_mul s.R0
  have h (B : ℝ) : ∀ᶠ γ in 𝓝[>] (-2:ℝ), eps γ*B < 1/32 := by
    exact (lim.mul_const B).eventually (gt_mem_nhds (by norm_num : (0:ℝ)*B < 1/32))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-2:ℝ) < -4/3),
    l.eventually (gt_mem_nhds (sub_pos.mpr s.right)),
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20)),
    h (Mbound s.K s.K s.P0),h (5+s.P0*(2+s.P0))] with γ hγ h1 h2 h3 h4
  exact ⟨hγ.1,hγ.2,h1,h2,h3.le,h4.le⟩

variable {s : Sizes} {γ L : ℝ}
theorem exponents (w : Small s γ) :
    0 < beta γ ∧ beta γ ≤ 3/5 ∧ 0 < m γ ∧ m γ ≤ 1 ∧
    eps γ = 2*beta γ-1 ∧ 0 < eps γ ∧ eps γ ≤ 1 ∧ eps γ ≤ γ+2 := by
  have hd : 0 < 2-γ := by linarith [w.high]
  have hb : 0 < beta γ := div_pos (by norm_num) hd
  have hb' : beta γ ≤ 3/5 := (div_le_iff₀ hd).mpr (by linarith [w.high])
  have hm : 0 < m γ := by unfold m; linarith [w.low]
  have hm' : m γ ≤ 1 := by unfold m; linarith [w.high]
  have rel : eps γ=2*beta γ-1 := by
    unfold eps m beta
    field_simp
    ring
  refine ⟨hb,hb',hm,hm',rel,mul_pos hb hm,by linarith,?_⟩
  have h := mul_le_mul_of_nonneg_right hb' hm.le
  unfold eps; unfold m at h ⊢
  linarith [w.low]

theorem params (w : Small s γ) (hL : L ∈ Icc (π/4) s.upper)
    (hs : drift L ≤ 0) (hr : L-π/4 ≤ s.R0*eps γ) :
    Params (beta γ) (m γ) (cos (2*L)) (amp γ L)
      (Mbound s.K s.K (amp γ L)) s.κ := by
  obtain ⟨hb,hb',hm,hm',rel,he,_,_⟩ := exponents w
  have sinp := sin_pos_of_pos_of_lt_pi (x:=2*L) (by linarith [hL.1,pi_pos])
    (by linarith [hL.2,s.endangle])
  unfold drift at hs
  have an : cos (2*L) ≤ 0 := by linarith [(div_le_iff₀ sinp).mp hs]
  have ca := abs_cos_sub_cos_le (2*L) (π/2)
  rw [cos_pi_div_two,sub_zero,abs_of_nonpos an,abs_of_nonneg (by linarith [hL.1] : 0 ≤ 2*L-π/2)] at ca
  have ha : cos (2*L)^2 ≤ 1/100 := by
    have q : -(1/10:ℝ) ≤ cos (2*L) := by linarith [w.near]
    nlinarith
  have r0 : 0 < 1-cos (2*L)^2 := by linarith
  have hp : 0 ≤ amp γ L := div_nonneg (by linarith) (mul_pos he r0).le
  have eq := div_mul_cancel₀ (-6*cos (2*L)) (mul_pos he r0).ne'
  change amp γ L*(eps γ*(1-cos (2*L)^2))=_ at eq
  have bound : amp γ L ≤ s.P0 := by
    apply (mul_le_mul_iff_right₀ he).mp
    unfold Sizes.P0
    linarith only [eq,ca,hr,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ 1-cos (2*L)^2 by linarith) (mul_nonneg hp he.le)]
  have kk := s.hk
  have k0 : 0 ≤ s.K := by linarith
  have p0 := hp.trans bound
  have lm : Mbound s.K s.K (amp γ L) ≤ Mbound s.K s.K s.P0 := by
    unfold Mbound Hbound
    linarith only [bound,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp bound 2) k0]
  have om : 5+amp γ L*(2+amp γ L) ≤ 5+s.P0*(2+s.P0) := by
    gcongr
  refine ⟨hb,hb',hm,hm',rel,ha,an,hp,?_,(mul_le_mul_of_nonneg_left om he.le).trans w.minus,
    (mul_le_mul_of_nonneg_left lm he.le).trans w.plus,?_,?_⟩
  · unfold eps at eq
    linarith only [eq]
  · unfold Sizes.κ; have : 0 < s.K := by linarith
    positivity
  · unfold Sizes.κ; exact div_le_self (by norm_num) (by linarith)
end Cone.Window
#print axioms Cone.Window.params
#print axioms Cone.Window.eventually_small
