import Root
import Invert
import Transform
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Rational RealAnalysis

def Forward (s : Sizes) (γ L : ℝ) (f v : ℝ → ℝ) (z d t : ℝ) : Prop :=
  1 ≤ Jerr s.K*z^2 ∨
  (z ≤ 1 ∧ 7 ≤ s.K ∧ |-(amp γ L*t)/2| ≤ s.K ∧ t = sin (2*L) ∧
   (∃ h ∈ Ioo 0 s.η, Z (beta γ) γ f h = z ∧ V γ f v h = d) ∧
   ∀ x ∈ Ioo 0 s.η, |drift (L-x)-drift L| ≤ s.K*Z (beta γ) γ f x ∧ V γ f v x ≤ s.K)

theorem supply {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ}
    (w : Small s γ) (a : Family s γ f v) (hL : L ∈ Icc (π/4) s.upper)
    (root : endpoint s γ f v L = 0) (z d t : ℝ)
    (input : Forward s γ L (f L) (v L) z d t) :
    Inverse (beta γ) (amp γ L) t s.K z d := by
  rcases input with bulk|⟨small,big,ampb,rfl,⟨h,hh,rfl,rfl⟩,bd⟩
  · exact Or.inl bulk
  obtain ⟨hb,hb',_,_,er,he,_,_⟩ := exponents w
  have rel : beta γ*(1-γ/2)=1 := by
    have hd : 0 < 2-γ := by linarith [w.high]
    unfold beta
    field_simp
  let u := Z (beta γ) γ (f L)
  let j := V γ (f L) (v L)
  let q := fun x => drift (L-x)*j x-(7+(2*beta γ-2)/2)*u x-
    (2*beta γ-2)/(2*u x)*(j x^2-1)
  have pos : ∀ x ∈ Ioo 0 s.η, 0 < f L x :=
    fun x hx => a.pos L hL x ⟨hx.1,hx.2.le.trans (s.axis.le.trans hL.1)⟩
  have diff : ∀ x ∈ Ioo 0 s.η, HasDerivAt u (j x) x ∧ 0 < j x ∧ HasDerivAt j (q x) x := by
    intro x hx
    have e : x ∈ Ioc 0 s.η := ⟨hx.1,hx.2.le⟩
    exact transform hb rel (pos x hx) (a.inc L hL x e) (a.df L hL x e) (a.dv L hL x e)
  have hp : 0 < 1-γ/2 := by linarith [w.high]
  have zero : u 0 = 0 := by simp [u,Z,a.zero L hL,Real.zero_rpow hp.ne']
  have cu : ContinuousOn u (Icc 0 s.η) :=
    continuousOn_const.mul ((Real.continuous_rpow_const hp.le).comp_continuousOn (a.cont L hL))
  obtain ⟨g,gh,gt,ge,gi⟩ := inverse_curve hh zero cu diff
  have f0 := a.cont L hL 0 (left_mem_Icc.mpr s.heta.le)
  unfold ContinuousWithinAt at f0
  rw [a.zero L hL] at f0
  have lim := stress_limit w a hL
  rw [root] at lim
  have ps : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < f L x := by
    filter_upwards [Ioo_mem_nhdsGT s.heta] with x hx using pos x hx
  have l := weighted_zero hb rel ps (f0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT s.heta))) lim
  have st := sin_pos_of_pos_of_lt_pi (x:=2*L) (by linarith [hL.1,pi_pos])
    (by linarith [hL.2,s.endangle])
  have dr : 2*(2*beta γ-2+1)*(-(amp γ L*sin (2*L))/2) = drift L := by
    rw [show 2*beta γ-2+1=eps γ by linarith]
    unfold amp drift
    rw [show 1-cos (2*L)^2=sin (2*L)^2 by linarith [sin_sq_add_cos_sq (2*L)]]
    field_simp
  refine Or.inr ⟨small,abs_le.mpr ⟨by linarith,by linarith⟩,ampb,
    fun y => j (g y)^2,fun y => 2*q (g y),fun y => drift (L-g y),fun y => j (g y),
    ?_,?_,?_,?_,?_⟩
  · change j (g (u h))^2 = j h^2
    rw [gh]
  · intro y hy
    obtain ⟨_,eq,dj⟩ := gi y hy
    refine ⟨dj,?_⟩
    dsimp [q]
    rw [eq]
    ring
  · apply (l.comp gt).congr'
    filter_upwards [ge] with y ey
    change u (g y) ^ _ * (j (g y)^2-1) = _
    rw [ey]
  · intro y hy
    obtain ⟨x,eq,_⟩ := gi y ⟨hy.1,hy.2.le⟩
    rw [dr]
    have b : |drift (L-g y)-drift L| ≤ s.K*u (g y) := (bd _ x).1
    rw [eq] at b
    exact b
  · intro y hy
    have x := (gi y ⟨hy.1,hy.2.le⟩).1
    exact ⟨(diff _ x).2.1.le,(bd _ x).2,rfl⟩
end Cone.Window
#print axioms Cone.Window.supply
