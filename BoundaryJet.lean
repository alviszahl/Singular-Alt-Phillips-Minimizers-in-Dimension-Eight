import Selected
import Mathlib.Analysis.Calculus.FDeriv.Extend
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open RealAnalysis Barrier Rational

theorem jet_limit {z j : ℝ → ℝ} {C M : ℝ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < z x ∧ 0 < j x ∧
      |j x^2-1+2*C*z x| ≤ M*z x^2) :
    Tendsto j (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x => (j x-1)/z x) (𝓝[>] 0) (𝓝 (-C)) := by
  let q := fun x => (j x^2-1)/z x
  have t : Tendsto q (𝓝[>] 0) (𝓝 (-(2*C))) := by
    have e : Tendsto (fun x => M*z x) (𝓝[>] 0) (𝓝 0) := by simpa using hz.const_mul M
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => dist_nonneg) ?_ e)
    filter_upwards [h] with x hx
    have p := hx.1
    rw [Real.dist_eq,sub_neg_eq_add,show q x + 2*C = (j x^2-1+2*C*z x)/z x by
      unfold q; field_simp,abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [hx.2.2]
  have t2 : Tendsto (fun x => j x^2) (𝓝[>] 0) (𝓝 1) := by
    have e := (t.mul hz).add_const 1
    rw [mul_zero,zero_add] at e
    apply e.congr'
    filter_upwards [h] with x hx
    simp [q,hx.1.ne']
  have t1 : Tendsto j (𝓝[>] 0) (𝓝 1) := by
    have e := t2.sqrt
    rw [sqrt_one] at e
    apply e.congr'
    filter_upwards [h] with x hx using Real.sqrt_sq hx.2.1.le
  refine ⟨t1,?_⟩
  have e := t.div (t1.add_const 1) (by norm_num)
  rw [show -(2*C)/(1+1) = -C by ring] at e
  apply e.congr'
  filter_upwards [h] with x hx
  have a := hx.1
  have b := hx.2.1
  rw [Pi.div_apply]
  unfold q
  field_simp
  ring

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem z_cont : ContinuousOn (Z (beta γ) γ (f L)) (Icc 0 s.η) :=
  continuousOn_const.mul ((Real.continuous_rpow_const
    (show 0 ≤ 1-γ/2 by linarith [a.small.high])).comp_continuousOn (a.family.cont L a.angle))

theorem z_zero : Z (beta γ) γ (f L) 0 = 0 := by
  simp [Z,a.family.zero L a.angle,Real.zero_rpow (by linarith [a.small.high] : 1-γ/2 ≠ 0)]

theorem z_lim : Tendsto (Z (beta γ) γ (f L)) (𝓝[>] 0) (𝓝 0) := by
  have c := a.z_cont 0 (left_mem_Icc.mpr s.heta.le)
  unfold ContinuousWithinAt at c
  rw [a.z_zero] at c
  exact c.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT s.heta))

theorem j_lim :
    Tendsto (V γ (f L) (v L)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun h => (V γ (f L) (v L) h-1)/Z (beta γ) γ (f L) h)
      (𝓝[>] 0) (𝓝 (-(amp γ L*sin (2*L)))) := by
  apply jet_limit (M:=Jerr s.enlarge.K) a.z_lim
  have t := (a.z_lim.pow 2).const_mul (Jerr s.enlarge.K)
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : Jerr s.enlarge.K*(0:ℝ)^2 < 1)),
    Ioc_mem_nhdsGT s.heta] with h near hh
  have hL : h ∈ Ioc 0 L := ⟨hh.1,hh.2.trans (s.axis.le.trans a.angle.1)⟩
  have p := a.family.pos L a.angle h hL
  refine ⟨mul_pos (exponents a.small).1 (Real.rpow_pos_of_pos p _),
    mul_pos (a.family.inc L a.angle h hh) (Real.rpow_pos_of_pos p _),?_⟩
  rw [← mul_assoc (2:ℝ)]
  exact a.jet hL near

theorem z_ratio :
    Tendsto (fun h => Z (beta γ) γ (f L) h / h) (𝓝[>] 0) (𝓝 1) := by
  have diff : ∀ x ∈ Ioo 0 s.η, HasDerivAt (Z (beta γ) γ (f L)) (V γ (f L) (v L) x) x := by
    intro x hx
    have m := Ioo_subset_Ioc_self hx
    exact (transform (exponents a.small).1 a.patch.expo.2.2 (a.family.pos L a.angle _
      ⟨hx.1,hx.2.le.trans (s.axis.le.trans a.angle.1)⟩) (a.family.inc L a.angle x m)
      (a.family.df L a.angle x m) (a.family.dv L a.angle x m)).1
  have hd := hasDerivWithinAt_Ici_of_tendsto_deriv
    (show DifferentiableOn ℝ (Z (beta γ) γ (f L)) (Ioo 0 s.η) from
      fun x hx => (diff x hx).differentiableAt.differentiableWithinAt)
    ((a.z_cont _ (left_mem_Icc.mpr s.heta.le)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsGT s.heta) (e:=1) (by
      apply a.j_lim.1.congr'
      filter_upwards [Ioo_mem_nhdsGT s.heta] with x hx using (diff x hx).deriv.symm)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp (hd.mono Ioi_subset_Ici_self)
  exact ht.congr fun x => by simp [slope_def_field,a.z_zero]

#print axioms z_ratio
