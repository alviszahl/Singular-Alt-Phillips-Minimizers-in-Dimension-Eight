import ClassicalProfile
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Coercive Barrier

theorem collar_sin {x : ℝ} (h : |x-π/4| ≤ 1/4) : 1/2 ≤ sin (2*x) := by
  have a := Real.abs_sin_sub_sin_le (2*x) (π/2)
  rw [sin_pi_div_two,show 2*x-π/2=2*(x-π/4) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  linarith [(abs_le.mp a).1]

theorem collar_p {L x : ℝ} (l : L ∈ Icc (π/4) (π/4+1/4)) (h : x ∈ Icc 0 (1/4)) :
    1/64 ≤ p (L-x) ∧ p (L-x) ≤ 1 := by
  have a := collar_sin (x:=L-x) (abs_le.mpr ⟨by linarith [l.1,h.2],by linarith [l.2,h.1]⟩)
  unfold p
  constructor
  · linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) a 3]
  · linarith [pow_le_pow_left₀ (by linarith : 0 ≤ sin (2*(L-x))) (sin_le_one _) 3]

theorem collar_psi {L x : ℝ} (l : L ∈ Icc (π/4) (π/4+1/4)) (h : x ∈ Ioc 0 (1/4)) :
    x ≤ psi L (L-x) ∧ psi L (L-x) ≤ 2*x := by
  have c : Continuous (fun t : ℝ => cos (2*t)) := by fun_prop
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun t => cos (2*t))
    (fun t => -sin (2*t)*2) (show L-x < L by linarith [h.1]) c.continuousOn
    (fun t _ => by convert ((hasDerivAt_id' t).const_mul 2).cos using 1; simp)
  rw [sub_sub_cancel,eq_div_iff h.1.ne'] at e
  have a := collar_sin (x:=t) (abs_le.mpr ⟨by linarith [l.1,h.2,ht.1],by linarith [l.2,ht.2]⟩)
  unfold psi
  constructor <;> nlinarith [h.1,sin_le_one (2*t)]

structure Patch (γ L : ℝ) (f v : ℝ → ℝ) : Prop where
  l : L ∈ Icc (π/4) (π/4+1/4)
  hl : L < π/2
  hc : -1/20 ≤ cos (2*L)
  low : -2 < γ
  high : γ < -4/3
  coef : ∀ t ∈ Barrier.arc, B (beta γ,L) t ∈ Ioo (1/2) 5
  sol : Solves L (beta γ) γ (fun t => f (L-t)) (fun t => -v (L-t))

namespace Patch
variable {γ L : ℝ} {f v : ℝ → ℝ} (d : Patch γ L f v)
include d

theorem expo : 1/2 < beta γ ∧ beta γ ≤ 3/5 ∧ beta γ * (1-γ/2) = 1 := by
  have h : 0 < 2-γ := by linarith [d.high]
  unfold beta
  exact ⟨(lt_div_iff₀ h).mpr (by linarith [d.low]),(div_le_iff₀ h).mpr (by linarith [d.high]),
    by field_simp⟩

theorem inside {x : ℝ} (hx : x ∈ Ioc 0 (1/4)) : x ∈ Ioo 0 L := by
  have a := Real.abs_sin_le_abs (x:=π/2)
  rw [sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0<π/2)] at a
  exact ⟨hx.1,by linarith [hx.2,d.l.1]⟩

theorem values {x : ℝ} (hx : x ∈ Ioc 0 (1/4)) :
    1/4*x^beta γ ≤ f x ∧ f x ≤ 4*x^beta γ := by
  have hb : 0 < beta γ := by linarith [d.expo.1]
  have e := bounds_for_solution d.hl d.hc hb d.expo.2.1 d.low d.high d.expo.2.2
    d.sol d.coef (L-x) ⟨by linarith [(d.inside hx).2],by linarith [hx.1]⟩
  rw [sub_sub_cancel] at e
  obtain ⟨a,b⟩ := collar_psi d.l hx
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le a hb.le)
    (by norm_num)) e.1,?_⟩
  have k := Real.rpow_le_rpow (hx.1.le.trans a) b hb.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx.1.le] at k
  have m := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show beta γ ≤ 1 by linarith [d.expo.2.1])
  rw [Real.rpow_one] at m
  linarith [mul_le_mul_of_nonneg_right m (Real.rpow_nonneg hx.1.le (beta γ)),e.2]

theorem speed {x : ℝ} (hx : x ∈ Ioc 0 (1/4)) : 0 < v x ∧ HasDerivAt f (v x) x := by
  have a := inward d.hl (by linarith [d.expo.1]) (by linarith [d.high]) d.sol (d.inside hx)
  exact ⟨a.2.1,a.2.2.1⟩

theorem compare {x y : ℝ} (hx : x ∈ Ioc 0 (1/4)) (hy : y ∈ Ioc 0 (1/4))
    (h : x < y) : v y ≤ 64*v x := by
  have a := flux_decreasing d.hl (by linarith [d.expo.1]) (by linarith [d.high]) d.sol
    (show L-y ∈ Ioo 0 L from ⟨by linarith [(d.inside hy).2],by linarith [hy.1]⟩)
    (show L-x ∈ Ioo 0 L from ⟨by linarith [(d.inside hx).2],by linarith [hx.1]⟩)
    (by linarith)
  simp only [sub_sub_cancel] at a
  linarith [mul_le_mul_of_nonneg_right (collar_p d.l (Ioc_subset_Icc_self hy)).1 (d.speed hy).1.le,
    mul_le_mul_of_nonneg_right (collar_p d.l (Ioc_subset_Icc_self hx)).2 (d.speed hx).1.le]

theorem secants {x y : ℝ} (px : 0 < x) (hy : y ≤ 1/4) (lt : x < y) :
    v y*(y-x) ≤ 64*(f y-f x) ∧ f y-f x ≤ 64*v x*(y-x) := by
  have i : Icc x y ⊆ Ioc 0 (1/4) := fun _ ht => ⟨px.trans_le ht.1,ht.2.trans hy⟩
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f v lt
    (fun _ ht => (d.speed (i ht)).2.continuousAt.continuousWithinAt)
    (fun _ ht => (d.speed (i (Ioo_subset_Icc_self ht))).2)
  rw [eq_div_iff (sub_pos.mpr lt).ne'] at e
  have m := i (Ioo_subset_Icc_self ht)
  constructor
  · linarith [mul_le_mul_of_nonneg_right (d.compare m ⟨px.trans lt,hy⟩ ht.2) (sub_pos.mpr lt).le]
  · linarith [mul_le_mul_of_nonneg_right (d.compare ⟨px,lt.le.trans hy⟩ m ht.1) (sub_pos.mpr lt).le]

theorem scaled {x : ℝ} (hx : x ∈ Ioc 0 (1/4096)) :
    x^beta γ ≤ 65536*(v x*x) ∧ v x*x ≤ 512*x^beta γ := by
  have px := hx.1
  have a : x ∈ Ioc 0 (1/4) := ⟨px,by linarith [hx.2]⟩
  have b : 1024*x ∈ Ioc 0 (1/4) := ⟨by positivity,by linarith [hx.2]⟩
  have h := d.values a
  have z := (d.values b).1
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1024) px.le] at z
  have u := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤1024) d.expo.1.le
  rw [← Real.sqrt_eq_rpow,show Real.sqrt 1024 = 32 from
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ)<32)).mpr (by norm_num)] at u
  have g := mul_le_mul_of_nonneg_right u (Real.rpow_nonneg px.le (beta γ))
  have j := d.secants px b.2 (by linarith)
  have k := d.secants (show 0 < x/2 by positivity) a.2 (by linarith)
  have f0 := (d.values (show x/2 ∈ Ioc 0 (1/4) from ⟨by positivity,by linarith [a.2]⟩)).1
  have v0 := (d.speed a).1
  have r := Real.rpow_pos_of_pos px (beta γ)
  have s := Real.rpow_pos_of_pos (show 0 < x/2 by positivity) (beta γ)
  constructor <;> linarith [h.2,j.2,k.1,mul_pos v0 px]

theorem slope_square {x : ℝ} (hx : x ∈ Ioc 0 (1/4096)) :
    (1/65536^2)*x^(eps γ-1) ≤ v x^2 ∧ v x^2 ≤ 512^2*x^(eps γ-1) := by
  have a := d.scaled hx
  have px := hx.1
  have vp := (d.speed (show x ∈ Ioc 0 (1/4) from ⟨px,by linarith [hx.2]⟩)).1
  have e : eps γ - 1 + 2 = beta γ + beta γ := by
    have r := d.expo.2.2
    unfold eps m
    linarith
  have q : x^(eps γ-1)*x^2 = (x^beta γ)^2 := by
    rw [← Real.rpow_two x,← Real.rpow_add px,e,Real.rpow_add px,sq]
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos px)
    rw [mul_assoc,q]
    linarith [pow_le_pow_left₀ (Real.rpow_nonneg px.le _) a.1 2]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos px)
    rw [mul_assoc,q]
    linarith [pow_le_pow_left₀ (mul_pos vp px).le a.2 2]

#print axioms slope_square

theorem anchor_estimate :
    |Stress.H f v γ (lam γ) (1/4096)| ≤ (10:ℝ)^14 := by
  let x := (1:ℝ)/4096
  have px : 0 < x := by norm_num [x]
  have ux : x ≤ 1 := by norm_num [x]
  have b := d.expo
  have r := Real.rpow_le_rpow_of_exponent_ge px ux (show beta γ ≤ 1 by linarith [b.2.1])
  rw [Real.rpow_one] at r
  have s := Real.rpow_le_rpow_of_exponent_ge px ux (show 0 ≤ beta γ by linarith [b.1])
  rw [Real.rpow_zero] at s
  have val := d.values (show x ∈ Ioc 0 (1/4) from ⟨px,by norm_num [x]⟩)
  have lo : 1/16384 ≤ f x := by unfold x at *; linarith [val.1]
  have hi : f x ≤ 4 := by linarith [val.2]
  have p : 0 < f x := by linarith
  have rn := Real.rpow_nonneg p.le γ
  have ub := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/16384) lo
    (show γ ≤ 0 by linarith [d.high])
  have k := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/16384)
    (by norm_num) d.low.le
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤1/16384),Real.rpow_two] at k
  have q := d.scaled (show x ∈ Ioc 0 (1/4096) from ⟨px,le_rfl⟩)
  have vs : v x ≤ 512*4096 := by unfold x at *; linarith [q.2]
  have vp := (d.speed (show x ∈ Ioc 0 (1/4) from ⟨px,by norm_num [x]⟩)).1
  have bl : 0 ≤ lam γ := by unfold lam; nlinarith [b.1]
  have bu : lam γ ≤ 4 := by unfold lam; nlinarith [b.1,b.2.1]
  change |v x^2 - f x^γ + lam γ * f x^2| ≤ _
  rw [abs_le]
  constructor
  · linarith [sq_nonneg (v x),mul_nonneg bl (sq_nonneg (f x))]
  · linarith [pow_le_pow_left₀ vp.le vs 2,mul_le_mul bu (pow_le_pow_left₀ p.le hi 2)
      (sq_nonneg (f x)) (by norm_num : (0:ℝ)≤4)]

#print axioms anchor_estimate
