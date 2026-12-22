import Stability
import Mathlib.Analysis.InnerProductSpace.Calculus
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Cone.Window
open Cal

def surface (L : ℝ) := frontier (phase blocks L)
def defining (L : ℝ) (x : E8) := ‖(blocks x).2‖^2 - (tan L)^2*‖(blocks x).1‖^2

theorem surface_eq {L : ℝ} (ht : 0 < tan L) (x : E8) :
    x ∈ surface L ↔ ‖(blocks x).2‖ = tan L*‖(blocks x).1‖ := by
  constructor
  · exact fun h => frontier_lt_subset_eq (f := fun y => ‖(blocks y).2‖)
      (g := fun y => tan L*‖(blocks y).1‖) (by fun_prop) (by fun_prop) h
  · intro h
    simpa using boundary blocks ht h

theorem smooth_surface {L : ℝ} (ht : 0 < tan L) :
    ContDiff ℝ ∞ (defining L) ∧ (∀ x, x ∈ surface L ↔ defining L x = 0) ∧
      ∀ x ∈ surface L, x ≠ 0 → fderiv ℝ (defining L) x ≠ 0 := by
  have c : ContDiff ℝ ∞ (defining L) := by
    unfold defining
    exact ((show ContDiff ℝ ∞ (fun x => (blocks x).2) by fun_prop).norm_sq (𝕜 := ℝ)).sub
      (contDiff_const.mul ((show ContDiff ℝ ∞ (fun x => (blocks x).1) by fun_prop).norm_sq (𝕜 := ℝ)))
  refine ⟨c,fun x => ?_,?_⟩
  · rw [surface_eq ht,defining,sub_eq_zero,← mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).symm
  intro x hx nx zero
  have e := (surface_eq ht x).mp hx
  have nz : (blocks x).2 ≠ 0 := by
    intro eq
    rw [eq,norm_zero] at e
    have a := norm_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left ht.ne')
    exact nx (blocks.injective (by rw [map_zero]; exact Prod.ext a eq))
  let v := blocks.symm (0,(blocks x).2)
  have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have d := (c.differentiable (by simp) x).hasFDerivAt
  rw [zero] at d
  have h := (show HasFDerivAt (defining L) 0 (x + (0:ℝ) • v) by simpa using d).comp_hasDerivAt 0 line
  have k := ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).mul_const
    (‖(blocks x).2‖^2)).sub_const ((tan L)^2*‖(blocks x).1‖^2)
  have eq : (defining L ∘ fun t : ℝ => x + t • v) =
      fun t : ℝ => (1+t)^2*‖(blocks x).2‖^2 - tan L^2*‖(blocks x).1‖^2 := by
    ext t
    have a : (blocks x).2 + t • (blocks x).2 = (1+t) • (blocks x).2 := by rw [add_smul,one_smul]
    simp [defining,v,a,norm_smul,mul_pow]
  rw [eq] at h
  have b := h.unique k
  simp at b
  exact nz b


def leftMap : E8 →L[ℝ] E8 := blocks.symm.toContinuousLinearMap.comp
  ((ContinuousLinearMap.fst ℝ Four Four).prod (0 : Pair →L[ℝ] Four) |>.comp blocks.toContinuousLinearMap)
def rightMap : E8 →L[ℝ] E8 := ContinuousLinearMap.id ℝ E8 - leftMap
def shift (A B : ℝ) : E8 →L[ℝ] E8 :=
  (cos B / cos A) • leftMap + (sin B / sin A) • rightMap

theorem shift_blocks (A B : ℝ) (x : E8) :
    blocks (shift A B x) =
    ((cos B / cos A) • (blocks x).1,(sin B / sin A) • (blocks x).2) := by
  ext <;> simp [shift,rightMap,leftMap]

theorem geometry_signs {A : ℝ} (h : A ∈ Ioo 0 (π/2)) :
    0 < cos A ∧ 0 < sin A ∧ 0 < tan A :=
  ⟨cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],h.2⟩,
   sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos]),
   tan_pos_of_pos_of_lt_pi_div_two h.1 h.2⟩

theorem move_point {A B : ℝ} (ha : A ∈ Ioo 0 (π/2)) (hb : B ∈ Ioo 0 (π/2))
    {x : E8} (hx : x ∈ surface A) :
    shift A B x ∈ surface B ∧ ‖shift A B x‖ = ‖x‖ ∧ shift B A (shift A B x) = x := by
  obtain ⟨ca,sa,ta⟩ := geometry_signs ha
  obtain ⟨cb,sb,tb⟩ := geometry_signs hb
  have e := (surface_eq ta x).mp hx
  rw [tan_eq_sin_div_cos] at e
  refine ⟨?_,?_,?_⟩
  · rw [surface_eq tb,shift_blocks]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos cb ca),
      abs_of_pos (div_pos sb sa),e,tan_eq_sin_div_cos]
    field_simp
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [blocks_sq,blocks_sq x,shift_blocks]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos cb ca),
      abs_of_pos (div_pos sb sa),e]
    field_simp
    nlinarith [sin_sq_add_cos_sq A,sin_sq_add_cos_sq B]
  · apply blocks.injective
    rw [shift_blocks,shift_blocks]
    simp only [smul_smul,show cos A/cos B*(cos B/cos A)=1 by field_simp,
      show sin A/sin B*(sin B/sin A)=1 by field_simp,one_smul]


def closeOn (R ε : ℝ) (S T : Set E8) :=
  ∀ x ∈ S, ‖x‖ ≤ R → ∃ y ∈ T, ‖y‖ ≤ R ∧ dist y x < ε

def convergence (L : ℝ → ℝ) :=
  let F := 𝓝[>] (-2:ℝ)
  let A := π/4
  Tendsto L F (𝓝 A) ∧
  Tendsto (fun γ => shift A (L γ)) F (𝓝 (ContinuousLinearMap.id ℝ E8)) ∧
  Tendsto (fun γ => shift (L γ) A) F (𝓝 (ContinuousLinearMap.id ℝ E8)) ∧
  (∀ᶠ γ in F, (∀ x ∈ surface A, shift A (L γ) x ∈ surface (L γ) ∧
    ‖shift A (L γ) x‖ = ‖x‖ ∧ shift (L γ) A (shift A (L γ) x) = x) ∧
    (∀ x ∈ surface (L γ), shift (L γ) A x ∈ surface A ∧
    ‖shift (L γ) A x‖ = ‖x‖ ∧ shift A (L γ) (shift (L γ) A x) = x)) ∧
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ γ in F,
    closeOn R ε (surface A) (surface (L γ)) ∧ closeOn R ε (surface (L γ)) (surface A)

theorem converges {L : ℝ → ℝ} (lim : Tendsto L (𝓝[>] (-2:ℝ)) (𝓝 (π/4))) :
    convergence L := by
  let A := π/4
  have ha : A ∈ Ioo 0 (π/2) := ⟨by unfold A; linarith [pi_pos],by unfold A; linarith [pi_pos]⟩
  obtain ⟨c,s,_⟩ := geometry_signs ha
  have self : shift A A = ContinuousLinearMap.id ℝ E8 := by
    simp [shift,div_self c.ne',div_self s.ne',rightMap]
  have a : ContinuousAt (fun B => shift A B) A := by unfold shift; fun_prop
  have b : ContinuousAt (fun B => shift B A) A := by
    unfold shift
    fun_prop (disch := first | exact c.ne' | exact s.ne')
  have p := a.tendsto.comp lim
  have q := b.tendsto.comp lim
  simp only [Function.comp_def,self] at p q
  have ev := lim.eventually (isOpen_Ioo.mem_nhds ha)
  refine ⟨lim,p,q,ev.mono fun _ h => ⟨fun _ => move_point ha h,fun _ => move_point h ha⟩,?_⟩
  intro R hr ε he
  have aux {B D : ℝ} (h : B ∈ Ioo 0 (π/2)) (k : D ∈ Ioo 0 (π/2))
      (t : dist (shift B D) (ContinuousLinearMap.id ℝ E8) < ε/R) :
      closeOn R ε (surface B) (surface D) := by
    intro x hx hR
    obtain ⟨hy,eq,_⟩ := move_point h k hx
    refine ⟨_,hy,eq.le.trans hR,?_⟩
    rw [dist_eq_norm] at t ⊢
    exact ((shift B D - ContinuousLinearMap.id ℝ E8).le_opNorm x).trans_lt
      ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_lt ((lt_div_iff₀ hr).mp t))
  filter_upwards [ev,Metric.tendsto_nhds.mp p _ (div_pos he hr),
    Metric.tendsto_nhds.mp q _ (div_pos he hr)] with γ h u v
  exact ⟨aux ha h u,aux h ha v⟩
#print axioms converges
