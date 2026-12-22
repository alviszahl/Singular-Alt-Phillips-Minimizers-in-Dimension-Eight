import SingularFamily
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open RealAnalysis Barrier Rational

def Sizes.enlarge (s : Sizes) : Sizes :=
  { s with K := max (32*s.K) s.P0, hk := le_max_of_le_left (by linarith [s.hk]) }

variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ}

theorem patch_of (r : Ready s) (w : Small s γ) (a : Profiles s γ f v)
    (hl : L ∈ Icc (π/4) s.upper) : Patch γ L (f L) (v L) := by
  exact ⟨⟨hl.1,hl.2.trans r.width⟩,hl.2.trans_lt s.endangle,
    r.cosine.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos,hl.1])
      (by linarith [s.endangle]) (by linarith [hl.2])),w.low,w.high,a.coef L hl,a.classical L hl⟩

theorem enlarge_profiles (r : Ready s) (w : Small s γ) (a : Profiles s γ f v) :
    Profiles s.enlarge γ f v := by
  have e : s.K ≤ s.enlarge.K := le_max_of_le_left (by linarith [s.hk])
  have re : Ready s.enlarge := by
    refine ⟨r.width,r.cosine,r.depth,r.lower,r.large.trans e,?_⟩
    intro L hl h hh
    have t := r.drift L hl h hh
    exact ⟨t.1.trans e,t.2.trans (mul_le_mul_of_nonneg_right e hh.1.le)⟩
  exact re.makeProfiles fun _ hl => patch_of r w a hl

theorem amp_control (w : Small s γ) (hl : L ∈ Icc (π/4) s.upper)
    (hs : drift L ≤ 0) (hr : L-π/4 ≤ s.R0*eps γ) :
    |-(amp γ L*sin (2*L))/2| ≤ s.enlarge.K := by
  have p := params w hl hs hr
  have ca := abs_cos_sub_cos_le (2*L) (π/2)
  rw [cos_pi_div_two,sub_zero,abs_of_nonpos p.side,
    abs_of_nonneg (by linarith [hl.1] : 0 ≤ 2*L-π/2)] at ca
  have he := (exponents w).2.2.2.2.2.1
  have b : amp γ L ≤ s.P0 := by
    apply (mul_le_mul_iff_right₀ he).mp
    have e := p.balance
    unfold Sizes.P0
    unfold eps at *
    linarith only [e,ca,hr,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ 1-cos (2*L)^2 by linarith [p.smallAngle]) (mul_nonneg p.nonneg he.le)]
  rw [abs_div,abs_neg,abs_mul,abs_of_nonneg p.nonneg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_max_of_le_right
  linarith [mul_le_mul_of_nonneg_left (abs_sin_le_one (2*L)) p.nonneg,p.nonneg]

namespace Patch
variable {F G : ℝ → ℝ} (d : Patch γ L F G)
include d

theorem z_scale {x : ℝ} (hx : x ∈ Ioc 0 L) :
    psi L (L-x) ≤ 32*Z (beta γ) γ F x ∧ Z (beta γ) γ F x ≤ 4*psi L (L-x) := by
  have h : L-x ∈ Ico 0 L := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have b := d.expo
  have a := bounds_for_solution d.hl d.hc (by linarith [b.1]) b.2.1 d.low d.high
    b.2.2 d.sol d.coef (L-x) (Ico_subset_Icc_self h)
  rw [sub_sub_cancel] at a
  exact transformed_bounds b.1 b.2.1 d.low d.high b.2.2 (psi_pos d.hl h).le a

theorem v_scale {x : ℝ} (hx : x ∈ Ioc 0 (1/4096)) : V γ F G x ≤ 2048 := by
  have h : x ∈ Ioc 0 (1/4) := ⟨hx.1,by linarith [hx.2]⟩
  have b := d.expo
  have ng : 0 < -γ/2 := by linarith [d.high]
  have px := hx.1
  have val := d.values h
  have pf : 0 < F x := lt_of_lt_of_le (by positivity) val.1
  have k := Real.rpow_le_rpow pf.le val.2 ng.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Real.rpow_nonneg px.le _),
    ← Real.rpow_mul px.le,show beta γ * (-γ/2) = 1-beta γ by linarith [b.2.2]] at k
  have a := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4)
    (show -γ/2 ≤ 1 by linarith [d.low])
  rw [Real.rpow_one] at a
  have c := k.trans (mul_le_mul_of_nonneg_right a (Real.rpow_nonneg px.le _))
  have m := mul_le_mul_of_nonneg_left c (d.speed h).1.le
  have q := mul_le_mul_of_nonneg_right (d.scaled hx).2 (Real.rpow_nonneg px.le (1-beta γ))
  rw [mul_assoc (512:ℝ),← Real.rpow_add px,show beta γ+(1-beta γ)=1 by ring,
    Real.rpow_one] at q
  apply le_of_mul_le_mul_right _ px
  unfold V
  linarith only [q,mul_le_mul_of_nonneg_right m px.le]

end Patch

theorem forward_estimate (r : Ready s) (w : Small s γ) (a : Profiles s γ f v)
    (hl : L ∈ Icc (π/4) s.upper) (hs : drift L ≤ 0) (hr : L-π/4 ≤ s.R0*eps γ)
    {h : ℝ} (hh : h ∈ Ioc 0 L) :
    Forward s.enlarge γ L (f L) (v L) (Z (beta γ) γ (f L) h)
      (V γ (f L) (v L) h) (sin (2*L)) := by
  have d := patch_of r w a hl
  have ek : 32*s.K ≤ s.enlarge.K := le_max_left _ _
  have big : 10^14 ≤ s.enlarge.K := by linarith [r.large]
  have z := d.z_scale hh
  by_cases e : h < s.η
  · have hq : h ∈ Ioc 0 (1/4) := ⟨hh.1,by linarith [r.depth]⟩
    refine Or.inr ⟨by linarith [z.2,(collar_psi d.l hq).2,r.depth],by linarith,
      amp_control w hl hs hr,rfl,⟨h,⟨hh.1,e⟩,rfl,rfl⟩,?_⟩
    intro x hx
    change x ∈ Ioo 0 s.η at hx
    have xq : x ∈ Ioc 0 (1/4) := ⟨hx.1,by linarith [hx.2,r.depth]⟩
    have xz := (collar_psi d.l xq).1.trans (d.z_scale (Ioo_subset_Ioc_self (d.inside xq))).1
    have xp : 0 ≤ Z (beta γ) γ (f L) x := by linarith [hx.1]
    have k : 0 ≤ s.K := by linarith [s.hk]
    exact ⟨(r.drift L hl x (Ioo_subset_Ioc_self hx)).2.trans
      (by linarith only [mul_le_mul_of_nonneg_left xz k,mul_le_mul_of_nonneg_right ek xp]),
      (d.v_scale ⟨hx.1,by linarith [hx.2,r.depth]⟩).trans (by linarith)⟩
  · left
    have hq : s.η ∈ Ioc 0 (1/4) := ⟨s.heta,by linarith [r.depth]⟩
    have m : psi L (L-s.η) ≤ psi L (L-h) := by
      unfold psi
      apply sub_le_sub _ le_rfl
      exact (Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [hh.2]) (by linarith [d.hl,s.heta]) (by linarith))
    have zz : (1:ℝ)/131072 ≤ Z (beta γ) γ (f L) h := by
      linarith [r.depth,(collar_psi d.l hq).1,z.1]
    have j : (10:ℝ)^14 ≤ Jerr s.enlarge.K := by
      have : 0 < s.enlarge.K := by linarith
      unfold Jerr
      linarith [show 0 ≤ 8*s.enlarge.K*(6*s.enlarge.K*s.enlarge.K) by positivity,
        show 0 ≤ 2*s.enlarge.K*s.enlarge.K by positivity]
    exact le_trans (by norm_num : (1:ℝ) ≤ 10^14*(1/131072)^2)
      (mul_le_mul j (pow_le_pow_left₀ (by norm_num) zz 2) (sq_nonneg _) (by linarith))

#print axioms forward_estimate
