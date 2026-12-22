import AngularEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
open Real Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Window
open Cal

theorem norm_along {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → E} {v : E} {t : ℝ} (d : HasDerivAt g v t) (p : 0 < ‖g t‖) :
    HasDerivAt (fun r => ‖g r‖) (⟪g t,v⟫/‖g t‖) t := by
  have e := d.norm_sq.sqrt (sq_pos_of_pos p).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at e
  apply e.congr_deriv
  field_simp

theorem regular_open : IsOpen {x | regular x} :=
  (isOpen_ne_fun blocks.continuous.fst continuous_const).inter
    (isOpen_ne_fun blocks.continuous.snd continuous_const)

theorem regular.distance_deriv {g : ℝ → E8} {w : E8} {t : ℝ} (d : HasDerivAt g w t)
    (p : regular (g t)) (L : ℝ) :
    HasDerivAt (fun r => distanceAngle L (g r)) (⟪angular (g t),w⟫/‖g t‖) t := by
  have p1 := norm_pos_iff.mpr p.1
  have p2 := norm_pos_iff.mpr p.2
  have pr := p.positive
  have h : HasDerivAt (fun s => blocks (g s)) (blocks w) t :=
    blocks.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  have a := norm_along h.fst p1
  have b := norm_along h.snd p2
  apply ((b.div a p1.ne').arctan.const_sub L).congr_deriv
  rw [block_inner,angular,blocks.apply_symm_apply]
  simp only [real_inner_smul_left,Pi.div_apply]
  rw [show sin (angle blocks (g t)) = ‖(blocks (g t)).2‖/‖g t‖ from
      (eq_div_iff pr.ne').mpr p.radii.2,
    show cos (angle blocks (g t)) = ‖(blocks (g t)).1‖/‖g t‖ from
      (eq_div_iff pr.ne').mpr p.radii.1]
  have eq : 1+(‖(blocks (g t)).2‖/‖(blocks (g t)).1‖)^2 =
      ‖g t‖^2/‖(blocks (g t)).1‖^2 := by
    rw [blocks_sq (g t),div_pow]; field_simp
  rw [eq]
  field_simp
  ring

namespace Selected
variable {s : Sizes} {γ L : ℝ} {f v : ℝ → ℝ → ℝ} (a : Selected s γ L f v)
include a

theorem along {g : ℝ → E8} {w : E8} {t : ℝ} (d : HasDerivAt g w t)
    (p : regular (g t)) (nz : distanceAngle L (g t) ≠ 0) :
    HasDerivAt (fun r => candidate blocks γ L (f L) (g r))
      ⟪gradientField γ L (f L) (v L) (g t),w⟫ t := by
  have dr := norm_along d p.positive
  have dh := regular.distance_deriv d p L
  have reg : ∀ᶠ r in 𝓝 t, regular (g r) :=
    d.continuousAt.eventually (regular_open.mem_nhds p)
  rcases lt_or_gt_of_ne nz with n|n
  · have e : (fun r => candidate blocks γ L (f L) (g r)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [reg,dh.continuousAt.eventually (gt_mem_nhds n)] with r hr h
      rw [a.physical_value hr,polarValue,if_neg (not_lt.mpr (le_of_lt h))]
    rw [gradientField,if_neg n.not_gt,inner_zero_left]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e
  · have h : distanceAngle L (g t) ∈ Ioo 0 L :=
      ⟨n,sub_lt_self _ p.bounds.1⟩
    have df := (inward a.patch.hl (exponents a.small).1
      (by linarith [a.small.high]) a.patch.sol h).2.2.1
    have q := (dr.rpow_const (p:=beta γ) (.inl p.positive.ne')).mul (df.comp t dh)
    apply (q.congr_of_eventuallyEq (f₁:=fun r => candidate blocks γ L (f L) (g r)) ?_).congr_deriv
    · rw [gradientField,if_pos n,combine,real_inner_smul_left,inner_add_left,
        real_inner_smul_left,real_inner_smul_left,radial,real_inner_smul_left]
      simp only [Function.comp_apply,Real.rpow_sub_one p.positive.ne']
      ring
    · filter_upwards [reg,dh.continuousAt.eventually (lt_mem_nhds n)] with r hr h
      rw [a.physical_value hr,polarValue,if_pos h]
      rfl

#print axioms along
