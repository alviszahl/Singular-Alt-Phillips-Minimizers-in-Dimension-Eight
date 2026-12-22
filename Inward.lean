import Root
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Coercive RealAnalysis

theorem weight_deriv {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) :
    0 < p x ∧ HasDerivAt p (p x * drift x) x := by
  have sp := sin_pos_of_pos_of_lt_pi (x:=2*x) (by linarith [hx.1]) (by linarith [hx.2])
  have hh : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2:ℝ)
  unfold p drift
  refine ⟨by positivity, ?_⟩
  convert ((hh.sin.pow 3).div_const 8) using 1
  norm_num
  field_simp
  ring

theorem slopes {L b γ : ℝ} {f v : ℝ → ℝ}
    (hl : L < π/2) (hb : 0<b) (hg : γ<0) (a : Barrier.Solves L b γ f v)
    {x : ℝ} (hx : x ∈ Ioo 0 L) :
    v x < 0 ∧ HasDerivAt v
      (-drift x*v x-b*(b+6)*f x+γ/2*(f x)^(γ-1)) x := by
  have hp : ∀ t ∈ Ioo 0 L, 0 < p t := fun t ht =>
    (weight_deriv ⟨ht.1,ht.2.trans hl⟩).1
  have cp : Continuous p := by unfold p; fun_prop
  have sub : Icc 0 x ⊆ Ico 0 L := fun _ ht => ⟨ht.1,ht.2.trans_lt hx.2⟩
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope (fun t => p t*v t)
    (fun t => -p t*(b*(b+6)*f t+(-γ/2)*f t^(γ-1))) hx.1
    (cp.continuousOn.mul (a.1.slope.mono sub))
    (fun t ht => a.2.2 t ⟨ht.1,ht.2.trans hx.2⟩)
  have py : y ∈ Ioo 0 L := ⟨hy.1,hy.2.trans hx.2⟩
  have fy := a.1.positive y py
  have px := hp x hx
  constructor
  · have ng := neg_pos.mpr hg
    have neg := mul_neg_of_neg_of_pos (neg_neg_of_pos (hp y py))
      (show 0 < b*(b+6)*f y+(-γ/2)*f y^(γ-1) by positivity)
    rw [eq,show p 0=0 by simp [p],zero_mul,sub_zero,sub_zero] at neg
    exact neg_of_mul_neg_right (show p x*v x < 0 by simpa using (div_lt_iff₀ hx.1).mp neg) px.le
  · have hd := (a.2.2 x hx).div (weight_deriv ⟨hx.1,hx.2.trans hl⟩).2 px.ne'
    have hh := hd.congr_of_eventuallyEq (f₁:=v) (by
      filter_upwards [cp.continuousAt.eventually (lt_mem_nhds px)] with t ht
      simp [mul_div_cancel_left₀ _ (ne_of_gt ht)])
    convert hh using 1
    field_simp
    ring

theorem inward {L γ : ℝ} {f v : ℝ → ℝ}
    (hl : L < π/2) (hb : 0<beta γ) (hg : γ<0)
    (a : Barrier.Solves L (beta γ) γ (fun t => f (L-t)) (fun t => -v (L-t)))
    {h : ℝ} (hh : h ∈ Ioo 0 L) :
    0<f h ∧ 0<v h ∧ HasDerivAt f (v h) h ∧ HasDerivAt v
      (drift (L-h)*v h-lam γ*f h+γ/2*(f h)^(γ-1)) h := by
  have ht : L-h ∈ Ioo 0 L := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have hv := slopes hl hb hg a ht
  have hf := a.1.diff _ ht
  have hd := (hasDerivAt_id' h).const_sub L
  have d1 := hf.comp h hd
  have d2 := hv.2.comp h hd
  have pos := a.1.positive _ ht
  simp only [sub_sub_cancel,neg_lt_zero] at pos hv
  refine ⟨pos,hv.1,?_,?_⟩
  · simpa [Function.comp_def] using d1
  · simpa [Function.comp_def,lam,Pi.neg_def] using d2.neg
end Cone.Window
#print axioms Cone.Window.inward
