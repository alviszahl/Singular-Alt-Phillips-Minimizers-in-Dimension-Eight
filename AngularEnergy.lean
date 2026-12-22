import EnergyMeasure
open Real Set Filter Topology MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace Cone.Window.Selected
open Cal Vertex
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem Lpos : 0 < L := by linarith [a.angle.1,pi_pos]

theorem energy_test {g : ℝ → ℝ} (c : ContinuousOn g (Ioc 0 L))
    {K : ℝ} (b : ∀ h ∈ Ioc 0 s.η, ‖g h‖ ≤ K*h^(eps γ-1)) :
    IntegrableOn g (Ioc 0 L) := by
  have i : IntervalIntegrable (fun h : ℝ => h^(eps γ-1)) volume 0 s.η :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [(exponents a.small).2.2.2.2.2.1])
  have sub : Ioc 0 s.η ⊆ Ioc 0 L := Ioc_subset_Ioc_right (s.axis.le.trans a.angle.1)
  have j : IntegrableOn g (Ioc 0 s.η) := by
    apply (i.1.const_mul K).mono' ((c.mono sub).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh using b h hh
  have k := (c.mono (show Icc s.η L ⊆ Ioc 0 L from
    fun x hx => ⟨s.heta.trans_le hx.1,hx.2⟩)).integrableOn_Icc (μ:=volume)
  apply (j.union k).mono_set
  exact fun x hx => (le_total x s.η).imp (fun p => ⟨hx.1,p⟩) (fun p => ⟨p,hx.2⟩)

theorem angular_grad_int :
    Integrable (fun t => if 0 < L-t then
      (beta γ*f L (L-t))^2 + v L (L-t)^2 else 0) angleMeasure := by
  apply inward_integrable a.Lpos (g:=fun h => (beta γ*f L h)^2 + v L h^2)
  have c := ((continuousOn_const (c:=beta γ)).mul a.values_cont.1).pow 2
  apply (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self).add
  apply a.energy_test (a.values_cont.2.pow 2) (K:=s.K)
  intro h hh
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (a.data.slopeBound L a.angle h hh).2

theorem angular_pot_int :
    Integrable (fun t => if 0 < L-t then f L (L-t)^γ else 0) angleMeasure := by
  apply inward_integrable a.Lpos (g:=fun h => f L h^γ)
  apply a.energy_test ((a.values_cont.1.mono Ioc_subset_Icc_self).rpow_const
    (fun h hh => .inl (a.family.pos L a.angle h hh).ne')) (K:=((1:ℝ)/4)^γ)
  intro h hh
  have p := hh.1
  have low := (a.patch.values (show h ∈ Ioc 0 (1/4) from
    ⟨p,by linarith [hh.2,a.ready.depth]⟩)).1
  have t := Real.rpow_le_rpow_of_nonpos (by positivity) low (show γ ≤ 0 by linarith [a.small.high])
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) (Real.rpow_nonneg p.le _),
    ← Real.rpow_mul p.le,show beta γ * γ = eps γ-1 by
      linarith [a.patch.expo.2.2,(exponents a.small).2.2.2.2.1]] at t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_trans (by positivity) low) γ)]
  exact t

#print axioms angular_grad_int
#print axioms angular_pot_int

theorem candidate_cont : Continuous (candidate blocks γ L (f L)) :=
  lift_continuous blocks a.Lpos a.patch.hl (exponents a.small).1 a.patch.sol.1.cont a.patch.sol.2.1

theorem pot_int {R : ℝ} (p : 0 < R) :
    IntegrableOn (fun x => W γ (candidate blocks γ L (f L) x)) (ball 0 R) := by
  have m := a.candidate_cont.measurable
  have mw : Measurable (fun x => W γ (candidate blocks γ L (f L) x)) := by
    unfold W
    exact Measurable.ite (measurableSet_lt measurable_const m) (m.pow_const γ) measurable_const
  apply separate_energy mw (α:=beta γ*γ) (by linarith [a.patch.expo.2.2,(exponents a.small).1])
    a.angular_pot_int _ p
  intro d r t pr ht
  rw [a.physical_value (coord_regular d pr ht),distanceAngle,coord_radius d pr ht,
    coord_angle d pr ht,polarValue]
  split
  · rename_i ph
    have pf := a.family.pos L a.angle _ (show L-t ∈ Ioc 0 L from
      ⟨ph,sub_le_self _ ht.1.le⟩)
    rw [W,if_pos (by positivity),Real.mul_rpow (Real.rpow_nonneg pr.le _) pf.le,
      ← Real.rpow_mul pr.le]
  · simp [W]

theorem grad_int {R : ℝ} (p : 0 < R) :
    IntegrableOn (fun x => ‖gradientField γ L (f L) (v L) x‖^2) (ball 0 R) := by
  apply separate_energy (a.gradient_meas.norm.pow_const (2:ℕ)) (α:=2*(beta γ-1))
    (by linarith [(exponents a.small).1]) a.angular_grad_int _ p
  intro d r t pr ht
  let E := (coord_regular d pr ht).axes
  have e (b c : ℝ) : ‖combine (coords (d,r,t)) b c‖^2 = b^2+c^2 := E.sq b c
  rw [gradientField,distanceAngle,coord_radius d pr ht,coord_angle d pr ht]
  split
  · rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,e,two_mul,Real.rpow_add pr,sq]
  · simp

theorem energy_local (x : E8) {R : ℝ} (p : 0 < R) :
    MemLp (candidate blocks γ L (f L)) 2 (vol (ball x R)) ∧
    MemLp (gradientField γ L (f L) (v L)) 2 (vol (ball x R)) ∧
    Integrable (fun y => W γ (candidate blocks γ L (f L) y)) (vol (ball x R)) := by
  have c := a.candidate_cont
  have sub : ball x R ⊆ ball (0:E8) (R+‖x‖) := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    exact (norm_le_norm_sub_add y x).trans_lt (add_lt_add_left
      (show ‖y-x‖ < R from (dist_eq_norm y x) ▸ mem_ball.mp hy) _)
  have p' : 0 < R+‖x‖ := by positivity
  refine ⟨?_,?_,(a.pot_int p').mono_set sub⟩
  · apply (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
    exact ((c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
      ball_subset_closedBall
  · exact (memLp_two_iff_integrable_sq_norm a.gradient_meas.aestronglyMeasurable).mpr
      ((a.grad_int p').mono_set sub)

#print axioms energy_local
