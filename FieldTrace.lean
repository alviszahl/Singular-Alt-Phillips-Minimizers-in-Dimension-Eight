import BoundaryJet
open Real Set Filter Topology
noncomputable section
namespace Cone.Window
open Rational

def X (L h : ℝ) := cos (2*(L-h))
def S (L h : ℝ) := sin (2*(L-h))
def Y (L h : ℝ) := X L h - cos (2*L)
def normalizer (L h : ℝ) := √(R (cos (2*L)) (X L h))
def radialN (L h : ℝ) := 7/4*Y L h/normalizer L h
def angularN (L h : ℝ) := S L h/normalizer L h
def radialD (γ L : ℝ) (f : ℝ → ℝ) (h : ℝ) :=
  if 0 < h then 1-radialN L h/Z (beta γ) γ f h else -5/2
def angularD (γ L : ℝ) (f v : ℝ → ℝ) (h : ℝ) :=
  if 0 < h then (V γ f v h-angularN L h)/Z (beta γ) γ f h
  else -S L h*(amp γ L/(1-amp γ L*Y L h))

theorem norm_sq {L h : ℝ} (ha : cos (2*L)^2 ≤ 1/100) :
    normalizer L h ^ 2 = R (cos (2*L)) (X L h) :=
  Real.sq_sqrt (by linarith [(lower (x:=X L h) ha).1])

theorem y_ratio (L : ℝ) :
    Tendsto (fun h => Y L h/h) (𝓝[>] 0) (𝓝 (2*sin (2*L))) := by
  have a : HasDerivAt (Y L) (2*sin (2*L)) 0 := by
    unfold Y X
    convert ((((hasDerivAt_id' (0:ℝ)).const_sub L).const_mul 2).cos.sub_const
      (cos (2*L))) using 1
    simp
    ring
  have b := (hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp a.hasDerivWithinAt
  exact b.congr fun t => by simp [slope_def_field,Y,X]

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem sin_pos : 0 < sin (2*L) := sin_pos_of_pos_of_lt_pi
  (by linarith [pi_pos,a.angle.1]) (by linarith [a.patch.hl])

theorem n_zero : normalizer L 0 = sin (2*L) := by
  simp [normalizer,R,X,show 1-cos (2*L)^2=sin (2*L)^2 by linarith [sin_sq_add_cos_sq (2*L)],
    Real.sqrt_sq a.sin_pos.le]

theorem n_pos (h : ℝ) : 0 < normalizer L h :=
  Real.sqrt_pos.mpr (by linarith [(lower (x:=X L h) a.calibration_params.smallAngle).1])

theorem n_lim : Tendsto (normalizer L) (𝓝[>] 0) (𝓝 (sin (2*L))) := by
  have c : Continuous (normalizer L) := by unfold normalizer R X; fun_prop
  simpa [a.n_zero] using (c.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto

theorem yz_lim :
    Tendsto (fun h => Y L h / Z (beta γ) γ (f L) h) (𝓝[>] 0) (𝓝 (2*sin (2*L))) := by
  have e := (y_ratio L).div a.z_ratio one_ne_zero
  rw [div_one] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact div_div_div_cancel_right₀ (ne_of_gt (show 0 < h from hh)) _ _

theorem radial_trace : ContinuousAt (radialD γ L (f L)) 0 := by
  have r : ContinuousWithinAt (radialD γ L (f L)) (Ioi 0) 0 := by
    have e := tendsto_const_nhds (x:=(1:ℝ)) |>.sub
      ((a.yz_lim.const_mul (7/4:ℝ)).div a.n_lim a.sin_pos.ne')
    rw [show 1-7/4*(2*sin (2*L))/sin (2*L) = radialD γ L (f L) 0 by
      simp [radialD]; have := a.sin_pos; field_simp; ring] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp [radialD,radialN,show 0 < h from hh]
    ring
  have l : ContinuousWithinAt (radialD γ L (f L)) (Iic 0) 0 := by
    apply (show ContinuousWithinAt (fun _ : ℝ => (-5/2:ℝ)) (Iic 0) 0 from continuousWithinAt_const).congr
    · intro h hh; simp [radialD,not_lt.mpr (show h ≤ 0 from hh)]
    · simp [radialD]
  exact (l.union r).continuousAt (by simp)

theorem normal_error :
    Tendsto (fun h => (1-angularN L h)/Z (beta γ) γ (f L) h) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (S L) := by unfold S; fun_prop
  have b : Continuous (Y L) := by unfold Y X; fun_prop
  have t : Tendsto (S L) (𝓝[>] 0) (𝓝 (sin (2*L))) := by
    simpa [S] using (c.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have y : Tendsto (Y L) (𝓝[>] 0) (𝓝 0) := by
    simpa [Y,X] using (b.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have p := a.sin_pos
  have e := ((a.yz_lim.mul y).const_mul (49/16:ℝ)).div
    (a.n_lim.mul (a.n_lim.add t)) (by positivity)
  rw [mul_zero,mul_zero,zero_div] at e
  apply e.congr'
  filter_upwards [t.eventually (lt_mem_nhds p),Ioc_mem_nhdsGT (show 0 < L by
    linarith [a.angle.1,pi_pos])] with h hp hh
  have np := a.n_pos h
  have sp : 0 < S L h := hp
  have zp : 0 < Z (beta γ) γ (f L) h :=
    mul_pos (exponents a.small).1 (Real.rpow_pos_of_pos (a.family.pos L a.angle h hh) _)
  have eq : normalizer L h ^ 2 = S L h ^ 2 + 49/16*Y L h^2 := by
    rw [norm_sq a.calibration_params.smallAngle]
    unfold R S Y X
    linarith [sin_sq_add_cos_sq (2*(L-h))]
  simp only [Pi.div_apply,angularN]
  field_simp
  linarith only [eq]

theorem angular_trace : ContinuousAt (angularD γ L (f L) (v L)) 0 := by
  have r : ContinuousWithinAt (angularD γ L (f L) (v L)) (Ioi 0) 0 := by
    have e := a.j_lim.2.add a.normal_error
    rw [add_zero,show -(amp γ L*sin (2*L)) = angularD γ L (f L) (v L) 0 by
      simp [angularD,S,Y,X,mul_comm]] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [angularD,if_pos (show 0 < h from hh)]
    ring
  have l : ContinuousWithinAt (angularD γ L (f L) (v L)) (Iic 0) 0 := by
    have c : ContinuousAt (fun h => -S L h*(amp γ L/(1-amp γ L*Y L h))) 0 := by
      unfold S Y X
      fun_prop (disch := simp)
    apply c.continuousWithinAt.congr
    · intro h hh; simp [angularD,not_lt.mpr (show h ≤ 0 from hh)]
    · simp [angularD]
  exact (l.union r).continuousAt (by simp)

#print axioms radial_trace
#print axioms angular_trace

