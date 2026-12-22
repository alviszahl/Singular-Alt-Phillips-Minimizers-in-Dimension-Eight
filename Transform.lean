import Stress
import Mathlib.Tactic.FieldSimp
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
def Z (b γ : ℝ) (f : ℝ → ℝ) (x : ℝ) := b*f x^(1-γ/2)
def V (γ : ℝ) (f v : ℝ → ℝ) (x : ℝ) := v x*f x^(-γ/2)

theorem transform {b γ x a : ℝ} {f v : ℝ → ℝ} (hb : 0 < b)
    (rel : b*(1-γ/2)=1) (hp : 0 < f x) (hv : 0 < v x)
    (df : HasDerivAt f (v x) x)
    (dv : HasDerivAt v (a*v x-b*(b+6)*f x+γ/2*(f x)^(γ-1)) x) :
    HasDerivAt (Z b γ f) (V γ f v x) x ∧ 0 < V γ f v x ∧
    HasDerivAt (V γ f v)
      (a*V γ f v x-(7+(2*b-2)/2)*Z b γ f x-
        (2*b-2)/(2*Z b γ f x)*(V γ f v x^2-1)) x := by
  refine ⟨?_,mul_pos hv (Real.rpow_pos_of_pos hp _),?_⟩
  · have h := (df.rpow_const (p:=1-γ/2) (.inl hp.ne')).const_mul b
    rw [show 1-γ/2-1= -γ/2 by ring] at h
    convert h using 1
    unfold V
    linear_combination -(v x*f x^(-γ/2))*rel
  have d := dv.mul (df.rpow_const (p:= -γ/2) (.inl hp.ne'))
  convert d using 1
  unfold Z V
  have t := Real.rpow_pos_of_pos hp (-γ/2)
  have m : f x^(γ-1) = 1/(f x*(f x^(-γ/2))^2) := by
    rw [eq_div_iff (by positivity),sq,← Real.rpow_add hp,mul_comm (f x) _,
      ← Real.rpow_add_one hp.ne',← Real.rpow_add hp,
      show γ-1+(-γ/2+-γ/2+1) = 0 by ring,Real.rpow_zero]
  rw [m,Real.rpow_sub_one hp.ne',
    show 1-γ/2 = -γ/2+1 by ring,Real.rpow_add_one hp.ne']
  field_simp
  linear_combination 2*(1-(f x^(-(γ/2)))^2*(v x)^2)*rel

theorem weighted_zero {b γ lm : ℝ} {f v : ℝ → ℝ} (hb : 0 < b)
    (rel : b*(1-γ/2)=1) (pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f x)
    (fz : Tendsto f (𝓝[>] 0) (𝓝 0))
    (stress : Tendsto (Stress.H f v γ lm) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => Z b γ f x^(2*b-2)*(V γ f v x^2-1)) (𝓝[>] 0) (𝓝 0) := by
  have lim := (stress.sub ((fz.pow 2).const_mul lm)).const_mul (b^(2*b-2))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at lim
  apply lim.congr'
  filter_upwards [pos] with x hx
  dsimp [Z,V,Stress.H]
  have e : (1-γ/2)*(2*b-2) = γ := by linear_combination 2*rel
  rw [Real.mul_rpow hb.le (Real.rpow_nonneg hx.le _),← Real.rpow_mul hx.le,e,
    mul_pow,sq (f x^(-γ/2)),← Real.rpow_add hx,add_halves]
  have one : f x^γ*f x^(-γ)=1 := by rw [← Real.rpow_add hx,add_neg_cancel,Real.rpow_zero]
  linear_combination -(b^(2*b-2)*v x^2)*one
end Cone.Window
#print axioms Cone.Window.transform
#print axioms Cone.Window.weighted_zero
