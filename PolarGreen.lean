import PolarTest
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Cone.Literature
open Cal Window
namespace PG

def unitR (w : Directions) (t : ℝ) : E8 := blocks.symm
  (cos t • (w.1 : Four),sin t • (w.2 : Four))
def unitH (w : Directions) (t : ℝ) : E8 := blocks.symm
  (sin t • (w.1 : Four),-cos t • (w.2 : Four))

theorem co (w : Directions) (r t : ℝ) : coords (w,r,t) = r • unitR w t := by
  apply blocks.injective
  simp [coords,Window.join,unitR,smul_smul]

theorem du (w : Directions) (L h : ℝ) :
    HasDerivAt (fun s => unitR w (L-s)) (unitH w (L-h)) h := by
  have u := (hasDerivAt_id' h).const_sub L
  have v := (u.cos.smul_const (w.1 : Four)).prodMk (u.sin.smul_const (w.2 : Four))
  simpa [unitR,unitH,Function.comp_def] using blocks.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt h v

theorem frame (w : Directions) {r t : ℝ} (pr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) :
    radial (coords (w,r,t)) = unitR w t ∧ angular (coords (w,r,t)) = unitH w t := by
  have c := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,pi_pos],ht.2⟩)
  have s := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])
  constructor
  · rw [radial,coord_radius w pr ht,co,inv_smul_smul₀ pr.ne']
  · rw [angular,coord_angle w pr ht,(coord_norms w pr ht).1,(coord_norms w pr ht).2]
    simp only [coords,Window.join,unitH,polarCoord_symm_apply,blocks.apply_symm_apply,inv_smul_smul₀ (mul_pos pr c).ne',inv_smul_smul₀ (mul_pos pr s).ne']


def residual (j : ℕ) (L : ℝ) (d : ℝ → ℝ) (φ : E8 → ℝ) (w : Directions) (r h : ℝ) :=
  weight L h * d h * ((7 - (j : ℝ)) * r^(6-j) * φ (r • unitR w (L-h)) +
    r^(7-j) * fderiv ℝ φ (r • unitR w (L-h)) (unitR w (L-h)))

theorem rc {j : ℕ} {L : ℝ} {d : ℝ → ℝ} {φ : E8 → ℝ} {w : Directions}
    (cd : ContinuousOn d (angles L)) (cs : ContDiff ℝ ∞ φ) :
    ContinuousOn (Function.uncurry (residual j L d φ w)) (univ ×ˢ angles L) := by
  have f := cs.continuous_fderiv (by simp)
  have g := cs.continuous
  have k : ContinuousOn (fun p : ℝ × ℝ => d p.2) (univ ×ˢ angles L) :=
    cd.comp continuous_snd.continuousOn fun _ hx => hx.2
  have z := (weight_smooth L).comp (continuous_snd (X:=ℝ) (Y:=ℝ))
  unfold Function.uncurry residual unitR
  apply ContinuousOn.mul (z.continuousOn.mul k)
  apply Continuous.continuousOn
  fun_prop

theorem ri {j : ℕ} (hj : j ≤ 1) {R L : ℝ} (pr : 0 < R) (d : ℝ → ℝ) {φ : E8 → ℝ}
    (cs : ContDiff ℝ ∞ φ) (out : ∀ x, R ≤ ‖x‖ → φ x = 0 ∧ fderiv ℝ φ x = 0)
    (w : Directions) (h : ℝ) (hh : h ∈ Ioo (L-π/2) L) :
    (∫ r in (0:ℝ)..R, residual j L d φ w r h) = 0 := by
  let v := unitR w (L-h)
  have q : φ (R • v) = 0 := (out _ (by
    change R ≤ ‖R • unitR w (L-h)‖
    rw [← co,coord_radius w pr ⟨by linarith [hh.2],by linarith [hh.1]⟩])).1
  have der (r : ℝ) : HasDerivAt (fun t : ℝ => weight L h * d h * (t^(7-j) * φ (t • v)))
      (residual j L d φ w r h) r := by
    have c : HasDerivAt (fun t : ℝ => t • v) v r := by simpa using (hasDerivAt_id' r).smul_const v
    have a := (cs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r c
    apply ((((hasDerivAt_id' r).pow (7-j)).mul a).const_mul (weight L h * d h)).congr_deriv
    simp [residual,v,Nat.cast_sub (show j ≤ 7 by omega),show 7-j-1=6-j by omega]
  have ci : Continuous (fun r => residual j L d φ w r h) := by
    have f := cs.continuous_fderiv (by simp)
    have g := cs.continuous
    unfold residual
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => der r) (ci.intervalIntegrable _ _),q]
  simp [show 7-j ≠ 0 by omega]


theorem residual_zero {j : ℕ} (hj : j ≤ 1) {R L : ℝ} (pr : 0 < R) {d : ℝ → ℝ}
    (cd : ContinuousOn d (angles L)) {φ : E8 → ℝ}
    (cs : ContDiff ℝ ∞ φ) (out : ∀ x, R ≤ ‖x‖ → φ x = 0 ∧ fderiv ℝ φ x = 0)
    (w : Directions) :
    (∫ r in (0:ℝ)..R, ∫ h in (L-π/2)..L, residual j L d φ w r h) = 0 := by
  have le : L-π/2 ≤ L := by linarith [pi_pos]
  have i : Integrable (Function.uncurry (residual j L d φ w))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc (L-π/2) L))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set _ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact (rc cd cs |>.mono (Set.prod_mono (subset_univ _) Subset.rfl)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  simp only [intervalIntegral.integral_of_le pr.le,intervalIntegral.integral_of_le le]
  rw [integral_integral_swap i,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro h hh
  rw [← intervalIntegral.integral_of_le pr.le]
  exact ri hj pr d cs out w h hh

theorem angular_reduce {L : ℝ} (j : ℕ) (hj : j ≤ 1) (d e A : ℝ → ℝ)
    (cd : ContinuousOn d (angles L)) (ce : ContinuousOn e (angles L))
    (ia : IntegrableOn A (angles L))
    (weak : ∀ φ g : ℝ → ℝ, Continuous φ → Continuous g →
      (∀ h, HasDerivAt φ (g h) h) →
      (∫ h in (L-π/2)..L, weight L h*((A h-(7-j : ℝ)*d h)*φ h+e h*g h)) = 0)
    (F : Vec) (a : R8)
    (data : ∀ x : E8, regular x →
      F x = (‖x‖^j)⁻¹ • combine x (d (distanceAngle L x)) (e (distanceAngle L x)) ∧
      a x = A (distanceAngle L x)/‖x‖^(j+1))
    (φ : E8 → ℝ) (cs : ContDiff ℝ ∞ φ) (w : Directions) {r : ℝ} (pr : 0 < r) :
    (∫ h in (L-π/2)..L, r^7 * weight L h * (fderiv ℝ φ (coords (w,r,L-h))
      (F (coords (w,r,L-h))) + φ (coords (w,r,L-h)) * a (coords (w,r,L-h)))) =
    (∫ h in (L-π/2)..L, residual j L d φ w r h) := by
  let ψ := fun h => φ (r • unitR w (L-h))
  let g := fun h => fderiv ℝ φ (r • unitR w (L-h)) (r • unitH w (L-h))
  have c := cs.continuous
  have k := cs.continuous_fderiv (by simp)
  have cf : Continuous ψ := by unfold ψ unitR; fun_prop
  have cg : Continuous g := by unfold g unitR unitH; fun_prop
  have df (h : ℝ) : HasDerivAt ψ (g h) h := by
    exact (cs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt h ((du w L h).const_smul r)
  let B := fun h => weight L h*((A h-(7-j : ℝ)*d h)*ψ h+e h*g h)
  have z : (∫ h in (L-π/2)..L, B h) = 0 := weak ψ g cf cg df
  have q : L-π/2 ≤ L := by linarith [pi_pos]
  have u : uIcc (L-π/2) L = angles L := uIcc_of_le q
  have i : IntervalIntegrable B volume (L-π/2) L := by
    have cw := (weight_smooth L).continuousOn (s:=angles L)
    have b : IntervalIntegrable A volume (L-π/2) L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le q).mpr (ia.mono_set Ioc_subset_Icc_self)
    rw [← u] at cw cd ce
    exact (((b.sub (cd.intervalIntegrable.const_mul (7-j : ℝ))).mul_continuousOn cf.continuousOn).add
      (ce.intervalIntegrable.mul_continuousOn cg.continuousOn)).continuousOn_mul cw
  have ir : IntervalIntegrable (residual j L d φ w r) volume (L-π/2) L := by
    apply ContinuousOn.intervalIntegrable
    rw [u]
    exact (rc (w:=w) (j:=j) cd cs).comp (f:=fun h => (r,h))
      (by fun_prop) (fun _ hh => ⟨mem_univ _,hh⟩)
  rw [← add_zero (∫ h in (L-π/2)..L, residual j L d φ w r h),
    ← mul_zero (r^(6-j)),← z,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ir (i.const_mul _),
    intervalIntegral.integral_of_le q,intervalIntegral.integral_of_le q,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro h hh
  have ht : L-h ∈ Ioo 0 (π/2) := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  obtain ⟨eq,eq'⟩ := data _ (coord_regular w pr ht)
  have x : distanceAngle L (coords (w,r,L-h)) = h := by
    rw [distanceAngle,coord_angle w pr ht]; ring
  dsimp only
  rw [eq,eq',x,combine,(frame w pr ht).1,(frame w pr ht).2,coord_radius w pr ht,co]
  simp only [B,ψ,g,residual,map_smul,map_add,smul_eq_mul]
  interval_cases j <;> norm_num <;> field_simp <;> ring
end PG


set_option maxHeartbeats 800000 in
theorem polar_green {L : ℝ} (hl : 0 < L) (hu : L < π/2)
    (j : ℕ) (hj : j ≤ 1) (d e A : ℝ → ℝ)
    (cd : ContinuousOn d (angles L)) (ce : ContinuousOn e (angles L))
    (ia : IntegrableOn A (angles L))
    (weak : ∀ φ g : ℝ → ℝ, Continuous φ → Continuous g →
      (∀ h, HasDerivAt φ (g h) h) →
      (∫ h in (L-π/2)..L, weight L h*((A h-(7-j : ℝ)*d h)*φ h+e h*g h)) = 0)
    (F : Vec) (a : R8) (mf : Measurable F) (ma : Measurable a)
    (data : ∀ x : E8, regular x →
      F x = (‖x‖^j)⁻¹ • combine x (d (distanceAngle L x)) (e (distanceAngle L x)) ∧
      a x = A (distanceAngle L x)/‖x‖^(j+1)) : Cal.Div F a 
    := by
  intro φ cs hs
  obtain ⟨b,hb⟩ := (Metric.isBounded_iff_subset_ball (0:E8)).mp
    (show IsCompact (tsupport φ) from hs).isBounded
  let R := max 1 b
  have pr : 0 < R := lt_of_lt_of_le one_pos (le_max_left 1 _)
  have out (x : E8) (hx : R ≤ ‖x‖) : φ x = 0 ∧ fderiv ℝ φ x = 0 := by
    have hn : x ∉ tsupport φ := fun h =>
      (show b ≤ ‖x‖ from (le_max_right 1 b).trans hx).not_gt
        (by simpa [Metric.mem_ball] using hb h)
    exact ⟨by_contra fun h => hn (subset_tsupport φ h),
      by_contra fun h => hn (support_fderiv_subset ℝ h)⟩
  suffices ∀ w : Directions, (∫ r in (0:ℝ)..R, ∫ h in (L-π/2)..L,
      r^7 * weight L h * (fderiv ℝ φ (coords (w,r,L-h)) (F (coords (w,r,L-h))) +
      φ (coords (w,r,L-h)) * a (coords (w,r,L-h)))) = 0 by
    rw [← add_eq_zero_iff_eq_neg]
    rw [polar_test hl hu j hj d e A cd ce ia F a mf ma data φ cs hs R pr out]
    exact integral_eq_zero_of_ae (ae_of_all _ this)
  intro w
  refine Eq.trans ?_ (PG.residual_zero hj pr cd cs out w)
  rw [intervalIntegral.integral_of_le pr.le,
    intervalIntegral.integral_of_le pr.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact PG.angular_reduce j hj d e A cd ce ia weak F a data φ cs w hr.1
#print axioms polar_green
end Cone.Literature



