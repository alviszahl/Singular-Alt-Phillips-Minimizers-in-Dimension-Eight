import OneSide
open Real Set Filter Topology MeasureTheory
namespace Cone.RealAnalysis

noncomputable def stressValue (η : ℝ) (H : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (L : ℝ) :=
  H L - 2*(∫ h in Ioc 0 η, drift (L-h) * G L h)

/-- G(L,h) is the squared angular derivative, H(L) is the stress at
distance η. The central data z,D,F,w are as in center_sign. -/
theorem select_profile {b η ε c C B M : ℝ} {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (hb : b < π/2) (hb' : π/4 < b)
    (hη : 0 < η) (uη : η ≤ 1) (axis : η < π/4)
    (he : 0 < ε) (ue : ε ≤ 1) (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (small : (B+2*(M*C)*η)*ε < 24*(c*η)*(b-π/4))
    (hH : ContinuousOn H (Icc (π/4) b)) (bd : ∀ L ∈ Icc (π/4) b, |H L| ≤ B)
    (cont : ∀ h ∈ Ioc 0 η, ContinuousOn (fun L => G L h) (Icc (π/4) b))
    (meas : ∀ L ∈ Icc (π/4) b, AEStronglyMeasurable (G L) (volume.restrict (Ioc 0 η)))
    (bounds : ∀ L ∈ Icc (π/4) b, ∀ h ∈ Ioc 0 η,
      c*h^(ε-1) ≤ G L h ∧ G L h ≤ C*h^(ε-1))
    (coeff : ∀ L ∈ Icc (π/4) b, ∀ h ∈ Ioc 0 η,
      |drift (L-h)| ≤ M ∧ |drift (L-h)-drift L| ≤ M*h)
    {z D F w : ℝ → ℝ}
    (zero : z 0 = 0) (cz : ContinuousOn z (Icc 0 η))
    (upper : ∀ h ∈ Ioc 0 η, z h ≤ h)
    (ode : ∀ h ∈ Ioo 0 η, HasDerivAt z (D h) h ∧ 0 < D h ∧
      D h ^ 2 - 1 = F h * w h ∧ 0 < w h)
    (lim : Tendsto F (𝓝[>] 0) (𝓝 (stressValue η H G (π/4)))) :
    ∃ L ∈ Icc (π/4) b, stressValue η H G L = 0 ∧ drift L ≤ 0 ∧
      24*(c*η)*(L-π/4) ≤ (B+2*(M*C)*η)*ε := by
  let S := Icc (π/4) b
  let T := Ioc (0:ℝ) η
  let A := fun L h => drift (L-h) * G L h
  have dc : ∀ L ∈ S, ∀ h ∈ T, ContinuousAt drift (L-h) := by
    intro L hL h hh
    exact (drift_deriv (x:=L-h) ⟨by linarith [hL.1,hh.2], by linarith [hL.2,hh.1]⟩).continuousAt
  have am : ∀ L ∈ S, AEStronglyMeasurable (A L) (volume.restrict T) := by
    intro L hL
    have co : ContinuousOn (fun h => drift (L-h)) T := fun h hh =>
      ((dc L hL h hh).comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    exact (co.aestronglyMeasurable measurableSet_Ioc).mul (meas L hL)
  have gu : ∀ L ∈ S, ∀ h ∈ T, |G L h| ≤ C*h^(ε-1) := by
    intro L hL h hh
    obtain ⟨lo,hi⟩ := bounds L hL h hh
    rw [abs_of_nonneg ((mul_nonneg hc.le (Real.rpow_nonneg hh.1.le _)).trans lo)]
    exact hi
  have au : ∀ L ∈ S, ∀ h ∈ T, |A L h| ≤ M*C*h^(ε-1) := by
    intro L hL h hh
    dsimp [A]
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (coeff L hL h hh).1 (gu L hL h hh) (abs_nonneg _) hM
  have hi : IntervalIntegrable (fun h : ℝ => h^(ε-1)) volume 0 η :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have gi : ∀ L ∈ S, IntegrableOn (G L) T := by
    intro L hL
    exact (hi.1.const_mul C).mono' (meas L hL)
      ((ae_restrict_mem measurableSet_Ioc).mono fun h hh => by
        rw [Real.norm_eq_abs]; exact gu L hL h hh)
  refine right_angle hb hb' hη uη he ue hc small
    (center_sign hη zero cz upper ode lim) ?_ gi
    (fun L hL h hh => (bounds L hL h hh).1) ?_
  · apply endpoint_continuity he am au hH
    intro h hh
    apply ContinuousOn.mul _ (cont h hh)
    intro L hL
    exact ((dc L hL h hh).comp (f := fun x : ℝ => x-h) (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  · intro L hL
    have ai : IntegrableOn (A L) T := (hi.1.const_mul (M*C)).mono' (am L hL)
      ((ae_restrict_mem measurableSet_Ioc).mono fun h hh => by
        rw [Real.norm_eq_abs]; exact au L hL h hh)
    exact error_bound (A:=fun h => drift (L-h)) hη uη he hM hC (bd L hL)
      (gi L hL) ai (gu L hL) (fun h hh => (coeff L hL h hh).2)
end Cone.RealAnalysis
#print axioms Cone.RealAnalysis.select_profile
