import Maximum
open Real Set Filter Topology
noncomputable section
namespace Cone.Coercive

/-- Applied to a difference of profiles on their common interval.
The bound at L is the only Dirichlet datum. -/
theorem ratio_bound {L M : ℝ} {f v : ℝ → ℝ}
    (hL : L < π/2) (hc : -1/20 ≤ cos (2*L)) (m : 0 ≤ M)
    (cf : ContinuousOn f (Icc 0 L)) (cv : ContinuousOn v (Ico 0 L))
    (endpt : f L ≤ M*w L)
    (df : ∀ x ∈ Ioo 0 L, HasDerivAt f (v x) x)
    (sub : ∀ x ∈ Ioo 0 L, 0 < f x → ∃ a, HasDerivAt (fun t => p t*v t) a x ∧
      -4*p x*f x ≤ a) :
    ∀ x ∈ Icc 0 L, f x ≤ M*w x := by
  intro x hx
  have wp : ∀ y ∈ Icc 0 L, 0 < w y := fun y hy => (bounds hL hc hy).2.1
  let F := fun t => f t/w t-M
  let D := fun t => (v t*w t-f t*j t)/w t^2
  let H := fun t => p t*v t*w t-f t*(p t*j t)
  have cF : ContinuousOn F (Icc 0 L) := by
    apply ContinuousOn.sub _ continuousOn_const
    exact cf.div (fun t _ => (derivs t).1.continuousAt.continuousWithinAt) (fun y hy => (wp y hy).ne')
  have e : F L ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ (wp L (right_mem_Icc.mpr
    (hx.1.trans hx.2)))).mpr endpt)
  have cH : ContinuousOn H (Ico 0 L) := by
    have r := cf.mono Ico_subset_Icc_self
    unfold H p w j
    fun_prop
  have dif : ∀ t ∈ Ioo 0 L, HasDerivAt F (D t) t ∧ (H t = 0 ↔ D t = 0) ∧
      (0 < H t → 0 < D t) ∧ (0 < F t → 0 < deriv H t) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have a := wp t ht'
    have sinp := sin_pos_of_pos_of_lt_pi (x:=2*t) (by linarith [ht.1]) (by linarith [ht.2])
    have b : 0 < p t := by unfold p; positivity
    have eq : H t = p t*w t^2*D t := by
      unfold H D
      field_simp
    have pp : 0 < p t*w t^2 := by positivity
    obtain ⟨dw,dj⟩ := derivs t
    have dt := df t ht
    refine ⟨?_,by rw [eq,mul_eq_zero,or_iff_right pp.ne'],?_,?_⟩
    · convert (dt.div dw a.ne').sub_const M using 1
    · rw [eq,mul_pos_iff_of_pos_left pp]; exact id
    intro pos
    have fp : 0 < f t := (div_pos_iff_of_pos_right a).mp (m.trans_lt (sub_pos.mp pos))
    obtain ⟨u,du,low⟩ := sub t ht fp
    have dh := ((du.mul dw).sub (dt.mul dj)).deriv
    change 0 < deriv (fun y => p y*v y*w y-f y*(p y*j y)) t
    erw [dh]
    have cmp := (bounds hL hc ht').2.2
    linarith only [mul_le_mul_of_nonneg_right low a.le,
      mul_le_mul_of_nonneg_left cmp (mul_pos fp b).le,mul_pos (mul_pos fp b) a]
  exact (div_le_iff₀ (wp x hx)).mp (sub_nonpos.mp
    (maximum cF e (by simp [H,p]) cH dif x hx))
end Cone.Coercive
#print axioms Cone.Coercive.ratio_bound
