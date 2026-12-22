import Variation
open MeasureTheory Filter Set Real Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Cone.Angular
open Cone.Coercive

theorem weight_pos {L x : ℝ} (hL : L < π/2) (hx : x ∈ Ioc 0 L) : 0 < p x := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*x by linarith [hx.1])
    (by linarith [hx.2])
  unfold p
  positivity

theorem bounded_lp {L : ℝ} {g : ℝ → ℝ} (mg : Measurable g)
    {C : ℝ} (b : ∀ x ∈ Ioc 0 L, ‖g x‖ ≤ C) : MemLp g 2 (arc L) := by
  have h : MemLp (fun _ : ℝ => (1:ℝ)) 2 (arc L) := by
    simpa using (power_lp (L:=L) (a:=0) (by norm_num))
  apply (h.const_mul C).mono' mg.aestronglyMeasurable
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa using b x hx

theorem tail_test {L x : ℝ} (hL : L < π/2) (hx : x ∈ Ioc 0 L) :
    ∃ a : L2 (arc L), ∀ (u : L2 (arc L)) (f : ℝ → ℝ), ⇑u =ᵐ[arc L] f →
      -1/20 ≤ cos (2*L) →
      IntervalIntegrable f volume x L ∧ ⟪u,a⟫ = ∫ t in x..L, f t := by
  have hp : ∀ t ∈ Icc x L, 0 < p t := fun t ht =>
    weight_pos hL ⟨hx.1.trans_le ht.1,ht.2⟩
  let g := (Ioc x L).indicator (fun t => (p t)⁻¹)
  have c : ContinuousOn (fun t => (p t)⁻¹) (Icc x L) :=
    ContinuousOn.inv₀ (by unfold p; fun_prop) (fun t ht => (hp t ht).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  have mg : MemLp g 2 (arc L) := by
    apply bounded_lp (C:=max C 0) (Measurable.indicator (by unfold p; fun_prop) measurableSet_Ioc)
    intro t _
    by_cases ht : t ∈ Ioc x L
    · rw [indicator_of_mem ht]
      exact le_max_of_le_left (hC t (Ioc_subset_Icc_self ht))
    · simp [indicator_of_notMem ht]
  refine ⟨mg.toLp g,?_⟩
  intro u f ef hc
  have hl := hx.1.trans_le hx.2
  obtain ⟨i,e⟩ := pairing hl hL hc u _ ef mg.coeFn_toLp
  have eq : (fun t => p t * g t * f t) = (Ioc x L).indicator f := by
    funext t
    by_cases ht : t ∈ Ioc x L
    · simp [g,ht,(hp t (Ioc_subset_Icc_self ht)).ne']
    · simp [g,ht]
  have sub : Ioc x L ⊆ Ioc (0:ℝ) L := Ioc_subset_Ioc_left hx.1.le
  rw [eq,intervalIntegral.integral_of_le hl.le,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr sub,← intervalIntegral.integral_of_le hx.2] at e
  rw [eq,intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le] at i
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2).mpr ?_,e⟩
  exact (i.mono_set sub).congr (indicator_ae_eq_restrict measurableSet_Ioc)

def rep {L : ℝ} (u : Pair (arc L)) (x : ℝ) := -(∫ t in x..L, u.2 t)

theorem arc_mem (L : ℝ) : ∀ᵐ x ∂arc L, x ∈ Ioc 0 L :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem rep_eq {L : ℝ} (hL : L < π/2) (hc : -1/20 ≤ cos (2*L))
    {u : Pair (arc L)} (hu : u ∈ space L) : ⇑u.1 =ᵐ[arc L] rep u := by
  obtain ⟨w,hw,tw⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (core L : Set (Pair (arc L))) from hu)
  have hw' : ∀ n, ∃ f d : ℝ → ℝ, ContinuousOn f (Icc 0 L) ∧ f L = 0 ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt f (d x) x) ∧
      ⇑(w n).1 =ᵐ[arc L] f ∧ ⇑(w n).2 =ᵐ[arc L] d := hw
  choose f d cf zf df ef ed using hw'
  obtain ⟨σ,hσ,tσ⟩ := (tendstoInMeasure_of_tendsto_Lp (continuous_fst.continuousAt.tendsto.comp tw)).exists_seq_tendsto_ae
  filter_upwards [arc_mem L,tσ,ae_all_iff.mpr ef] with x hx ht he
  obtain ⟨a,ha⟩ := tail_test hL hx
  have e (n : ℕ) : (w n).1 x = -⟪(w n).2,a⟫ := by
    obtain ⟨i,b⟩ := ha _ _ (ed n) hc
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      ((cf n).mono (Icc_subset_Icc_left hx.1.le))
      (fun t h => df n t ⟨hx.1.trans h.1,h.2⟩) i
    rw [he n,b,h,zf n,zero_sub,neg_neg]
  have lim : Tendsto (fun n => -⟪(w n).2,a⟫) atTop (𝓝 (-⟪u.2,a⟫)) :=
    ((continuous_snd.continuousAt.tendsto.comp tw).inner tendsto_const_nhds).neg
  unfold rep
  rw [← (ha u.2 _ EventuallyEq.rfl hc).2]
  apply tendsto_nhds_unique ht
  exact (lim.comp hσ.tendsto_atTop).congr (fun n => (e (σ n)).symm)

theorem rep_cont {L : ℝ} (hL : L < π/2) (hc : -1/20 ≤ cos (2*L))
    (u : Pair (arc L)) : ContinuousOn (rep u) (Ioc 0 L) := by
  intro x hx
  obtain ⟨a,ha,ax⟩ := exists_between hx.1
  have al := ax.le.trans hx.2
  obtain ⟨v,hv⟩ := tail_test hL (show a ∈ Ioc 0 L from ⟨ha,al⟩)
  have i := (hv u.2 _ EventuallyEq.rfl hc).1
  have hi : IntegrableOn (⇑u.2) (uIcc a L) := by
    rw [uIcc_of_le al,integrableOn_Icc_iff_integrableOn_Ioc]
    exact i.1
  have c := (intervalIntegral.continuousOn_primitive_interval_left hi).neg
  rw [uIcc_of_le al] at c
  exact (c x ⟨ax.le,hx.2⟩).mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ax)]
      with y hy h using ⟨le_of_lt h,hy.2⟩)

#print axioms rep_eq
#print axioms rep_cont

