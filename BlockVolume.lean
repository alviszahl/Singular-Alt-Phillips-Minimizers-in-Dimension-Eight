import FieldMeasurable
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.PolarCoord
open Real Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Cone.Window
open Cal

theorem blocks_volume : MeasurePreserving blocks volume volume := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m:=4) (n:=4)).symm
  have h := (PiLp.volume_preserving_ofLp (Fin 4 ⊕ Fin 4)).comp e.measurePreserving
  have g := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 => ℝ)).comp h
  exact ((PiLp.volume_preserving_toLp (Fin 4)).prod (PiLp.volume_preserving_toLp (Fin 4))).comp g

abbrev Direction := sphere (0 : Four) 1
abbrev Radius := Ioi (0:ℝ)
def surf := (volume : Measure Four).toSphere
def rad := Measure.volumeIoiPow 3
def ray (p : Direction × Radius) : Four := (p.2 : ℝ) • (p.1 : Four)

instance : IsFiniteMeasure surf := by unfold surf; infer_instance
instance : SigmaFinite rad := by unfold rad; infer_instance

theorem ray_volume : MeasurePreserving ray (surf.prod rad) volume := by
  have e := MeasurePreserving.symm (homeomorphUnitSphereProd Four).toMeasurableEquiv
    (volume : Measure Four).measurePreserving_homeomorphUnitSphereProd
  have c := (measurePreserving_subtype_coe (μa:=volume)
    (measurableSet_singleton (0:Four)).compl).comp e
  rw [Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff]),show Module.finrank ℝ Four = 4 by simp [Four]] at c
  exact c

theorem join_volume : MeasurePreserving blocks.symm volume volume :=
  MeasurePreserving.symm blocks.toHomeomorph.toMeasurableEquiv blocks_volume

theorem double_ray : MeasurePreserving (fun z : (Direction × Radius) × (Direction × Radius) =>
    blocks.symm (ray z.1,ray z.2)) ((surf.prod rad).prod (surf.prod rad)) volume :=
  join_volume.comp (ray_volume.prod ray_volume)

#print axioms double_ray

theorem shuffle :
    MeasurePreserving (fun z : (Direction × Direction) × Radius × Radius =>
      ((z.1.1,z.2.1),(z.1.2,z.2.2))) ((surf.prod surf).prod (rad.prod rad))
      ((surf.prod rad).prod (surf.prod rad)) := by
  have e := (measurePreserving_prodAssoc surf rad rad).symm
  have t := ((Measure.measurePreserving_swap (μ:=surf) (ν:=rad)).prod (MeasurePreserving.id rad)).comp e
  have q := (measurePreserving_prodAssoc rad surf rad).comp t
  exact (measurePreserving_prodAssoc surf rad (surf.prod rad)).symm.comp
    (((MeasurePreserving.id surf).prod q).comp (measurePreserving_prodAssoc surf surf (rad.prod rad)))

def join (d : Direction × Direction) (r : ℝ × ℝ) :=
  blocks.symm (r.1 • (d.1 : Four),r.2 • (d.2 : Four))

theorem join_preserving :
    MeasurePreserving (fun z : (Direction × Direction) × Radius × Radius =>
      join z.1 (z.2.1,z.2.2)) ((surf.prod surf).prod (rad.prod rad)) volume :=
  by
    have e := double_ray.comp shuffle
    convert e using 1


#print axioms join_preserving
