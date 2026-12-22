import Inward
import Opening
open Real Set Filter Topology
namespace Cone.Window
open Barrier Coercive
-- At a fixed angular coordinate, flux is decreasing.
theorem flux_decreasing {L b γ : ℝ} {f v : ℝ → ℝ}
    (hl : L < π/2) (hb : 0<b) (hg : γ<0) (a : Solves L b γ f v) :
    StrictAntiOn (fun x => p x*v x) (Ioo 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx => (a.2.2 x hx).continuousAt.continuousWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(a.2.2 x hx).deriv]
  have hp := (weight_deriv (x:=x) ⟨hx.1,hx.2.trans hl⟩).1
  have hf := a.1.positive _ hx
  have hn := neg_pos.mpr hg
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (by positivity)

-- Moving sample point x = L-h. Fixed-angle comparison controls values.
theorem moving {s : Sizes} {γ : ℝ} {f v : ℝ → ℝ → ℝ} (w : Small s γ)
    (cosb : -1/20 ≤ cos (2*s.upper))
    (coef : ∀ L ∈ Icc (π/4) s.upper, ∀ t ∈ arc, B (beta γ,L) t ∈ Ioo (1/2) 5)
    (sol : ∀ L ∈ Icc (π/4) s.upper, Solves L (beta γ) γ
      (fun t => f L (L-t)) (fun t => -v L (L-t)))
    {h : ℝ} (hh : h ∈ Ioo 0 (π/4)) :
    ContinuousOn (fun L => f L h) (Icc (π/4) s.upper) := by
  have hb : 0<beta γ := by linarith [(exponents w).1]
  have rel : beta γ*(1-γ/2)=1 := by
    have hd : 0<2-γ := by linarith [w.high]
    unfold beta
    field_simp
  let S := Icc (π/4) s.upper
  let F := fun L t => f L (L-t)
  have cmp : ∀ L ∈ S, ∀ R ∈ S, L<R → ∀ t ∈ Icc 0 L,
      |F R t-F L t| ≤ 16*(2*|R-L|)^beta γ := by
    intro L hl R hr lt t ht
    have hc := cosb.trans (cos_le_cos_of_nonneg_of_le_pi
      (by linarith [hr.1,pi_pos] : 0 ≤ 2*R) (by linarith [s.endangle]) (by linarith [hr.2]))
    have m := opening_modulus (by linarith [hl.1,pi_pos]) lt (hr.2.trans_lt s.endangle) hc
      hb (exponents w).2.1 w.low w.high rel (sol L hl) (sol R hr) (coef R hr) t ht
    rw [abs_of_nonneg (show 0 ≤ F R t-F L t from m.1), abs_of_pos (sub_pos.mpr lt)]
    exact m.2
  intro L hl
  have pt : L-h ∈ Ioo 0 L := ⟨by linarith [hl.1,hh.2],by linarith [hh.1]⟩
  have c : ContinuousAt (F L) (L-h) :=
    ((sol L hl).1.diff _ pt).continuousAt
  have lim : Tendsto (fun R => F L (R-h)) (𝓝[S] L) (𝓝 (f L h)) := by
    have e : F L (L-h) = f L h := by simp [F]
    rw [← e]
    exact (c.comp (f:=fun R => R-h) (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have cp : Continuous (fun R => 16*(2*|R-L|)^beta γ) :=
    continuous_const.mul ((continuous_rpow_const hb.le).comp
       (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have lim0 : Tendsto (fun R => 16*(2*|R-L|)^beta γ) (𝓝[S] L) (𝓝 0) := by
    simpa [zero_rpow hb.ne'] using (cp.continuousWithinAt (s:=S) (x:=L)).tendsto
  have d : Tendsto (fun R => f R h-F L (R-h)) (𝓝[S] L) (𝓝 0) := by
    apply squeeze_zero_norm' _ lim0
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show L<L+h by linarith [hh.1]))] with R hr near
    change R<L+h at near
    have hr' : R ∈ S := hr
    have h0 : 0≤R-h := by linarith [hr'.1,hh.2]
    rw [Real.norm_eq_abs,show f R h = F R (R-h) by simp [F]]
    rcases lt_trichotomy R L with lt|eq|lt
    · rw [abs_sub_comm,abs_sub_comm R L]
      exact cmp R hr L hl lt _ ⟨h0,by linarith [hh.1]⟩
    · subst R; simp [zero_rpow hb.ne']
    · exact cmp L hl R hr lt _ ⟨h0,by linarith⟩
  simpa using d.add lim
end Cone.Window
#print axioms Cone.Window.moving
