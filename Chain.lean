import Trace
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Cone.Cal
open Vertex
variable {U : Set E8} {m : ℝ} {u v : R8} {g d : Vec}

theorem pair_limit {f h a : R8} {F H : ℝ → R8}
    (mf : ∀ t, Measurable (F t)) (mh : ∀ t, Measurable (H t))
    (i : Integrable f (vol U)) (j : Integrable h (vol U))
    (bf : ∀ t, 0 < t → ∀ x, |F t x| ≤ |f x|)
    (bh : ∀ t, 0 < t → ∀ x, |H t x| ≤ |h x|)
    (lf : ∀ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (f x)))
    (lh : ∀ x, Tendsto (fun t => H t x) (𝓝[>] 0) (𝓝 (h x)))
    (ca : Continuous a) (ka : HasCompactSupport a) :
    Tendsto (fun t => ∫ x in U, (F t x - H t x)*a x) (𝓝[>] 0)
      (𝓝 (∫ x in U, (f x - h x)*a x)) := by
  obtain ⟨C,b⟩ := ka.isCompact.exists_bound_of_continuousOn ca.continuousOn
  have ba (x) : |a x| ≤ |C| := by
    by_cases e : a x = 0
    · simp [e]
    exact (Real.norm_eq_abs _).symm.le.trans
      ((b x (subset_tsupport a e)).trans (le_abs_self _))
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun t x => (F t x-H t x)*a x) (fun x => |C| *(|f x|+|h x|))
    (Eventually.of_forall fun t => (((mf t).sub (mh t)).mul ca.measurable).aestronglyMeasurable)
    ?_ ((i.abs.add j.abs).const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul (ba x) ((abs_sub _ _).trans (add_le_add (bf t ht x) (bh t ht x)))
        (abs_nonneg _) (abs_nonneg _)
  · exact ae_of_all _ fun x => ((lf x).sub (lh x)).mul_const _

theorem ip_meas {f h : Vec} (mf : Measurable f) (mh : Measurable h) :
    Measurable (fun x => ⟪f x,h x⟫) :=
  (show Continuous (fun p : E8 × E8 => ⟪p.1,p.2⟫) from
    continuous_fst.inner continuous_snd).measurable.comp (mf.prodMk mh)

theorem ip_int {g : Vec} (i : Integrable g (vol U)) (e : E8) :
    Integrable (fun x => ⟪g x,e⟫) (vol U) := by
  apply (i.norm.mul_const ‖e‖).mono'
  · exact (show Continuous (fun v : E8 => ⟪v,e⟫) from
      continuous_id.inner continuous_const).comp_aestronglyMeasurable i.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _

theorem power_trace (hU : MeasurableSet U) (facts : SobolevFacts U)
    (hm : 0 < m) (hm' : m ≤ 1)
    (hu : Finite U (2*(m-1)) u g) (hv : Finite U (2*(m-1)) v d)
    (tr : SameTrace U u v g d) :
    SameTrace U (primitive m u) (primitive m v) (derivative m u g) (derivative m v d) := by
  apply (weak_iff hU _ _).mpr
  intro φ c k e
  have mt {z : R8} (mz : Measurable z) (t : ℝ) : Measurable (trunc m t ∘ z) :=
    Measurable.ite (measurableSet_lt measurable_const mz)
      ((mz.pow_const m).sub measurable_const) measurable_const
  have left := pair_limit (mt hv.val_meas) (mt hu.val_meas) (pr_int hv) (pr_int hu)
    (fun _ ht _ => (tr_bound hm ht).1) (fun _ ht _ => (tr_bound hm ht).1)
    (fun _ => (tr_lim hm _).1) (fun _ => (tr_lim hm _).1)
    ((c.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=e))) (k.fderiv_apply ℝ e)
  let R := fun (z : R8) (q : Vec) (t : ℝ) (x : E8) => slope m t (z x)*⟪q x,e⟫
  have mr {z : R8} {q : Vec} (mz : Measurable z) (mq : Measurable q) (t : ℝ) :
      Measurable (R z q t) :=
    (Measurable.ite (measurableSet_lt measurable_const mz)
      (measurable_const.mul (mz.pow_const (m-1))) measurable_const).mul
      (ip_meas mq measurable_const)
  have br (z : R8) (q : Vec) (t : ℝ) (ht : 0 < t) (x : E8) :
      |R z q t x| ≤ |⟪derivative m z q x,e⟫| := by
    unfold R derivative P
    rw [real_inner_smul_left,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (tr_bound hm ht).2 (abs_nonneg _)
  have lr (z : R8) (q : Vec) (x : E8) : Tendsto (fun t => R z q t x) (𝓝[>] 0)
      (𝓝 ⟪derivative m z q x,e⟫) := by
    unfold derivative
    rw [real_inner_smul_left]
    exact (tr_lim hm (z x)).2.mul_const _
  have right := pair_limit (mr hv.val_meas hv.grad_meas) (mr hu.val_meas hu.grad_meas)
    (ip_int (der_int hv) e) (ip_int (der_int hu) e) (br v d) (br u g) (lr v d) (lr u g)
    c.continuous k
  have eq := tendsto_nhds_unique left (right.neg.congr' (show
      (fun t => -(∫ x in U, (R v d t x-R u g t x)*φ x)) =ᶠ[𝓝[>] 0]
      (fun t => ∫ x in U, ((trunc m t ∘ v) x-(trunc m t ∘ u) x)*fderiv ℝ φ x e) from by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have a := (weak_iff hU _ _).mp (facts.lipschitz u v g d hu.toH1 hv.toH1 tr m t hm hm' ht) φ c k e
    simp only [Pi.sub_apply,inner_sub_left,real_inner_smul_left] at a
    exact (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _))).trans a.symm))
  simp only [Pi.sub_apply,inner_sub_left]
  exact eq.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)))
end Cone.Cal
#print axioms Cone.Cal.power_trace
