import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
open Real Set MeasureTheory Filter Topology
namespace Cone.Stress
noncomputable def H (f v : ℝ → ℝ) (γ lam x : ℝ) :=
  (v x)^2 - (f x)^γ + lam*(f x)^2

theorem derivative {f v : ℝ → ℝ} {x a γ lam : ℝ}
    (p : 0 < f x) (df : HasDerivAt f (v x) x)
    (dv : HasDerivAt v (a*v x-lam*f x+γ/2*(f x)^(γ-1)) x) :
    HasDerivAt (H f v γ lam) (2*(a*(v x)^2)) x := by
  unfold H
  convert ((dv.pow 2).sub (df.rpow_const (p:=γ) (Or.inl p.ne'))).add
    ((df.pow 2).const_mul lam) using 1
  norm_num
  ring

theorem endpoint {η γ lam : ℝ} {f v a : ℝ → ℝ} (hp : 0 < η)
    (pos : ∀ x ∈ Ioc 0 η, 0 < f x)
    (df : ∀ x ∈ Ioc 0 η, HasDerivAt f (v x) x)
    (dv : ∀ x ∈ Ioc 0 η, HasDerivAt v (a x*v x-lam*f x+γ/2*(f x)^(γ-1)) x)
    (ig : IntegrableOn (fun t => a t*(v t)^2) (Ioc 0 η)) :
    Tendsto (H f v γ lam) (𝓝[>] 0)
      (𝓝 (H f v γ lam η-2*(∫ t in Ioc 0 η, a t*(v t)^2))) := by
  let G := fun t => a t*(v t)^2
  have hi : IntervalIntegrable G volume 0 η :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).2 ig
  have hc := intervalIntegral.continuousOn_primitive_interval_left
    (show IntegrableOn G (uIcc 0 η) by
      rw [uIcc_of_le hp.le,integrableOn_Icc_iff_integrableOn_Ioc]; exact ig)
  have ht : Tendsto (fun x => ∫ t in x..η, G t) (𝓝[>] 0) (𝓝 (∫ t in (0:ℝ)..η, G t)) :=
    (hc 0 left_mem_uIcc).mono_left (nhdsWithin_le_of_mem (by rw [uIcc_of_le hp.le]; exact Icc_mem_nhdsGT hp))
  rw [← intervalIntegral.integral_of_le hp.le]
  refine (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hp] with x hx
  have sub : Icc x η ⊆ Ioc 0 η := fun _ hy => ⟨hx.1.trans_le hy.1,hy.2⟩
  have hd : ∀ y ∈ Icc x η, HasDerivAt (H f v γ lam) (2*G y) y :=
    fun y hy => derivative (pos y (sub hy)) (df y (sub hy)) (dv y (sub hy))
  have hm : IntervalIntegrable G volume x η := hi.mono_set (by
    rw [uIcc_of_le hp.le,uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1.le le_rfl)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy)) (hm.const_mul 2)
  rw [intervalIntegral.integral_const_mul] at eq
  linarith
end Cone.Stress
#print axioms Cone.Stress.endpoint
