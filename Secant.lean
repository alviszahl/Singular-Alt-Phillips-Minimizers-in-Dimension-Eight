import Slope
open Real Set Filter Topology
namespace Cone.Window
open Barrier Coercive

theorem speed_cont {S : Set ℝ} {r h : ℝ} (hh : h ∈ Ioo 0 r)
    {f v w : ℝ → ℝ → ℝ}
    (cv : ∀ x ∈ Ioo 0 r, ContinuousOn (fun L => f L x) S)
    (df : ∀ L ∈ S, ∀ x ∈ Ioo 0 r, HasDerivAt (f L) (v L x) x)
    (wp : ∀ L ∈ S, ∀ x ∈ Ioo 0 r, 0 < w L x)
    (cw : Continuous (fun q : ℝ × ℝ => w q.1 q.2))
    (anti : ∀ L ∈ S, StrictAntiOn (fun x => w L x*v L x) (Ioo 0 r)) :
    ContinuousOn (fun L => v L h) S := by
  intro L hl
  let W := fun L => w L h
  have wh : Continuous W := cw.comp (continuous_id.prodMk continuous_const)
  have lim : Tendsto (fun R => W R*v R h) (𝓝[S] L) (𝓝 (W L*v L h)) := by
    have sl := hasDerivAt_iff_tendsto_slope_left_right.mp (df L hl h hh)
    have nb : ∀ a : ℝ, a < W L*v L h →
        ∃ δ > (0:ℝ), ∀ R x : ℝ, |R-L|<δ → |x-h|<δ → ∀ y : ℝ, |y-v L h|<δ →
          a < w R x*y := by
      intro a ha
      have c : Continuous (fun z : (ℝ × ℝ) × ℝ => w z.1.1 z.1.2*z.2) :=
        (cw.comp continuous_fst).mul continuous_snd
      obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt (continuous_const (y:=a)) c).mem_nhds
        (x:=( (L,h),v L h)) ha)
      exact ⟨d,hd,fun R x e g y k => sub (show ((R,x),y) ∈ Metric.ball _ d by
        simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using And.intro (And.intro e g) k)⟩
    have sec : ∀ x ∈ Ioo 0 r, ContinuousOn (fun R => slope (f R) h x) S := by
      intro x hx
      simp only [slope_def_field]
      exact (cv x hx |>.sub (cv h hh)).div_const _
    have mvt : ∀ R ∈ S, ∀ x y : ℝ, x ∈ Ioo 0 r → y ∈ Ioo 0 r → x<y →
        ∃ t ∈ Ioo x y, v R t = slope (f R) x y := by
      intro R hr x y hx hy hxy
      have sub : Icc x y ⊆ Ioo 0 r := fun z hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
      rw [slope_def_field]
      exact exists_hasDerivAt_eq_slope _ _ hxy
        (fun t ht => (df R hr t (sub ht)).continuousAt.continuousWithinAt)
        (fun t ht => df R hr t (sub (Ioo_subset_Icc_self ht)))
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨d,hd,H⟩ := nb a ha
      obtain ⟨x,hx,h1,h2,h3⟩ := (Eventually.and (self_mem_nhdsWithin (s:=Ioi h) (a:=h))
        (Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hh.1 hh.2))
        (Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds h hd))
        (sl.2.eventually (Metric.ball_mem_nhds _ hd))))).exists
      change h<x at hx
      have a1 := (sec x h1 L hl).eventually (Metric.isOpen_ball.mem_nhds h3)
      filter_upwards [self_mem_nhdsWithin,a1,mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds L hd)] with R hr hs hn
      obtain ⟨t,ht,eq⟩ := mvt R hr h x hh h1 hx
      have tn : t ∈ Ioo 0 r := ⟨hh.1.trans ht.1,ht.2.trans h1.2⟩
      simp only [Metric.mem_ball,Real.dist_eq] at hn h2 hs
      have ht' : |t-h|<d := by rw [abs_lt] at *; constructor <;> linarith [ht.1,ht.2]
      exact (H R t hn ht' _ (eq.symm ▸ hs)).trans (anti R hr hh tn ht.1)
    · intro a ha
      have c : Continuous (fun z : (ℝ × ℝ) × ℝ => w z.1.1 z.1.2*z.2) :=
        (cw.comp continuous_fst).mul continuous_snd
      obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt c (continuous_const (y:=a))).mem_nhds
        (x:=((L,h),v L h)) ha)
      obtain ⟨x,hx,h1,h2,h3⟩ := (Eventually.and (self_mem_nhdsWithin (s:=Iio h) (a:=h))
        (Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hh.1 hh.2))
        (Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds h hd))
        (sl.1.eventually (Metric.ball_mem_nhds _ hd))))).exists
      change x<h at hx
      have a1 := (sec x h1 L hl).eventually (Metric.isOpen_ball.mem_nhds h3)
      filter_upwards [self_mem_nhdsWithin,a1,mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds L hd)] with R hr hs hn
      obtain ⟨t,ht,eq⟩ := mvt R hr x h h1 hh hx
      rw [slope_comm] at eq
      have tn : t ∈ Ioo 0 r := ⟨h1.1.trans ht.1,ht.2.trans hh.2⟩
      apply (anti R hr tn hh ht.2).trans
      apply sub (a:=((R,t),v R t))
      simp only [Metric.mem_ball,Real.dist_eq] at hn h2 hs
      simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq]
      refine ⟨⟨hn,?_⟩,by rw [eq]; exact hs⟩
      rw [abs_lt] at h2 ⊢
      constructor <;> linarith [ht.1,ht.2]
  have fin := lim.div (wh.continuousWithinAt.tendsto) (wp L hl h hh).ne'
  rw [mul_div_cancel_left₀ _ (show W L ≠ 0 from (wp L hl h hh).ne')] at fin
  apply fin.congr'
  filter_upwards [self_mem_nhdsWithin] with R hr
  exact mul_div_cancel_left₀ _ (wp R hr h hh).ne'
theorem slope_cont {s : Sizes} {γ : ℝ} {f v : ℝ → ℝ → ℝ} (w : Small s γ)
    (cosb : -1/20 ≤ cos (2*s.upper))
    (coef : ∀ L ∈ Icc (π/4) s.upper, ∀ t ∈ arc, B (beta γ,L) t ∈ Ioo (1/2) 5)
    (sol : ∀ L ∈ Icc (π/4) s.upper, Solves L (beta γ) γ
      (fun t => f L (L-t)) (fun t => -v L (L-t)))
    {h : ℝ} (hh : h ∈ Ioo 0 (π/4)) :
    ContinuousOn (fun L => sqSlope v L h) (Icc (π/4) s.upper) := by
  have hb : 0 < beta γ := by linarith [(exponents w).1]
  have hg : γ<0 := by linarith [w.high]
  have inc : ∀ L ∈ Icc (π/4) s.upper, ∀ x ∈ Ioo 0 (π/4), L-x ∈ Ioo 0 L :=
    fun L hl x hx => ⟨by linarith [hl.1,hx.2],by linarith [hx.1]⟩
  apply ContinuousOn.pow (n:=2)
  apply speed_cont (f:=f) (v:=v) (w:=fun L x => p (L-x)) hh
    (fun _ hx => moving w cosb coef sol hx)
  · intro L hl x hx
    exact (inward (hl.2.trans_lt s.endangle) hb hg (sol L hl) (h:=x)
      ⟨hx.1,hx.2.trans_le hl.1⟩).2.2.1
  · intro L hl x hx
    obtain ⟨a,b⟩ := inc L hl x hx
    exact (weight_deriv ⟨a,b.trans (hl.2.trans_lt s.endangle)⟩).1
  · unfold p
    fun_prop
  · intro L hl x hx y hy lt
    have a := flux_decreasing (hl.2.trans_lt s.endangle) hb hg (sol L hl)
      (inc _ hl _ hy) (inc _ hl _ hx) (by linarith)
    simpa using a
end Cone.Window
#print axioms Cone.Window.slope_cont
