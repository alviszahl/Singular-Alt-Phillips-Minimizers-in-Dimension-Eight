import CollarScale
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Angular.RegularData

structure Ready (s : Sizes) : Prop where
  width : s.upper ≤ π/4+1/4
  cosine : -1/20 ≤ cos (2*s.upper)
  depth : s.η = 1/4096
  lower : s.c = 1/65536^2
  large : 10^14 ≤ s.K
  drift : ∀ L ∈ Icc (π/4) s.upper, ∀ h ∈ Ioc 0 s.η,
    |RealAnalysis.drift (L-h)| ≤ s.K ∧
    |RealAnalysis.drift (L-h)-RealAnalysis.drift L| ≤ s.K*h

theorem Ready.makeProfiles {s : Sizes} {γ : ℝ} {f v : ℝ → ℝ → ℝ} (r : Ready s)
    (patch : ∀ L ∈ Icc (π/4) s.upper, Patch γ L (f L) (v L)) :
    Profiles s γ f v := by
  refine ⟨r.cosine,fun L hl => (patch L hl).coef,?_,?_,r.drift,fun L hl => (patch L hl).sol⟩
  · intro L hl
    unfold anchor
    rw [r.depth]
    exact (patch L hl).anchor_estimate.trans r.large
  · intro L hl x hx
    rw [r.depth] at hx
    rw [r.lower]
    have a := (patch L hl).slope_square hx
    exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_right (by linarith [r.large])
      (Real.rpow_nonneg hx.1.le _))⟩

theorem construct_window :
    ∃ s : Sizes, Ready s ∧ ∀ᶠ γ in 𝓝[>] (-2:ℝ), ∃ f v, Profiles s γ f v := by
  obtain ⟨b,⟨r,hb,hc,t⟩,width⟩ := (classical_window.and (Ioo_mem_nhdsGT
    (show π/4 < π/4+1/4 by linarith))).exists
  have a := Real.abs_sin_le_abs (x:=π/2)
  rw [sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0<π/2)] at a
  have he : 1/4096 < π/4 := by linarith
  obtain ⟨D,_,hd⟩ := drift_control he hb
  let s : Sizes := ⟨max D (10^14),1/65536^2,1/4096,b,
    le_max_of_le_right (by norm_num),by positivity,by positivity,by norm_num,he,r,hb⟩
  have ready : Ready s := by
    refine ⟨width.2.le,hc,rfl,rfl,le_max_right _ _,?_⟩
    intro L hl h hh
    have q := hd L hl h hh
    exact ⟨q.1.trans (le_max_left _ _),q.2.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hh.1.le)⟩
  refine ⟨s,ready,?_⟩
  filter_upwards [t,Ioo_mem_nhdsGT (by norm_num : (-2:ℝ)< -4/3)] with γ hs hg
  have all : ∀ L ∈ Icc (π/4) b, ∃ f v, Patch γ L f v := by
    intro L hl
    obtain ⟨coef,u,⟨_,sol⟩,_⟩ := hs L hl
    have cl := hc.trans (Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ 2*L by linarith [pi_pos,hl.1]) (by linarith) (by linarith [hl.2]))
    refine ⟨fun h => profile γ u (L-h),fun h => -velocity γ u (L-h),
      ⟨hl.1,hl.2.trans width.2.le⟩,hl.2.trans_lt hb,cl,hg.1,hg.2,coef,?_⟩
    simpa using sol
  choose! f v h using all
  exact ⟨f,v,ready.makeProfiles h⟩

theorem stress_roots :
    ∃ s : Sizes, Ready s ∧ ∀ᶠ γ in 𝓝[>] (-2:ℝ), ∃ f v L,
      Profiles s γ f v ∧ Family s γ f v ∧ L ∈ Icc (π/4) s.upper ∧
      endpoint s γ f v L = 0 ∧ RealAnalysis.drift L ≤ 0 ∧ L-π/4 ≤ s.R0*eps γ := by
  obtain ⟨s,r,w⟩ := construct_window
  refine ⟨s,r,?_⟩
  filter_upwards [w,eventually_small s] with γ h g
  obtain ⟨f,v,p⟩ := h
  have a := profiles_family g p
  obtain ⟨L,hl,e⟩ := choose g a
  exact ⟨f,v,L,p,a,hl,e⟩

#print axioms stress_roots
