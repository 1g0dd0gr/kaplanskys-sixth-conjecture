/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.SphereIntegrality.IntegralModels.DiskDescent
public import LeanK6.SphereIntegrality.IntegralModels.Action
public import LeanK6.SphereIntegrality.HarmonicMaps.Found

@[expose] public section
noncomputable section
namespace SphereIntegrality
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Latitude
open LocalSystems.Arithmetic
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 6800
set_option maxRecDepth 5400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module HarmonicMaps Harmonic Spheres
open Filter Topology

variable {G X : Type} [Group G] [MulAction G X]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K]
  {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) K)

def operator : G →* End K (Fin n → K) := Matrix.toLinAlgEquiv'.toMonoidHom.comp A

omit [IsUltrametricDist K] [ProperSpace K] [CharZero K] in
theorem operator_det (g : G) : LinearMap.det (operator A g) = (A g).det := by
  rw [← LinearMap.det_toMatrix']
  exact congrArg Matrix.det (Matrix.toLin'.symm_apply_apply (A g))

omit [CharZero K] in
theorem harmonic (D : Elliptic.ClosedHermitianForm G X) [MeasurableSpace D.E] [BorelSpace D.E]
    (span : Submodule.span K (Set.range A) = ⊤) (det : ∀ g, ‖(A g).det‖ = 1) :
    Nonempty (EMap D n (operator A)) := by
  have full : Submodule.span K (Set.range (operator A)) = ⊤ :=
    map_full A _ Matrix.toLin' (fun g => rfl) span
  exact exists_emap (Pi.basisFun K (Fin n)) (fun g => by rw [operator_det,det])
    (displacement _ _ full)

def Covered (D : Elliptic.ClosedHermitianForm G X) : Prop :=
  (∀ p, Subsingleton (D.chart p).G) ∧
  let := D.top
  ∃ (S N : Type) (_ : TopologicalSpace S) (_ : Group N) (_ : MulAction N S)
    (_ : SimplyConnectedSpace S) (_ : LocallyPathConnectedSpace S) (P : S → X), Paving P N

def HarmonicTilts : Prop :=
  ∀ {G X : Type} [Group G] [MulAction G X] [Group.FG G] [Nonempty X]
    (D : Elliptic.ClosedHermitianForm G X) [MeasurableSpace D.E] [BorelSpace D.E], Covered D →
    ∀ {n : ℕ} [NeZero n] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
      [ProperSpace K] [CharZero K] (A : G →* Matrix (Fin n) (Fin n) K),
      EMap D n (operator A) → HasTilts A ∅

theorem tilt_target (input : HarmonicTilts) [Group.FG G] [Nonempty X]
    (D : Elliptic.ClosedHermitianForm G X) (cov : Covered D) : TiltTarget G := by
  intro n _ K _ _ _ _ A span det
  let : MeasurableSpace D.E := borel D.E
  let : BorelSpace D.E := ⟨rfl⟩
  obtain ⟨U⟩ := harmonic A D span det
  exact input D cov K A U

theorem DiskGroup.covered {α : Type} (p : List α) (r : ℕ) [NeZero r] (h : 2 ≤ p.length) :
    Covered (DiskGroup.domain p r h) := by
  refine ⟨fun _ => inferInstanceAs (Subsingleton Unit),?_⟩
  exact ⟨Univ p.length,↥(relators p.length r),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,Labelled.param r,paving p.length r⟩

theorem sphere_of_harmonic (input : HarmonicTilts) : SphereTilts := by
  apply sphere_of_disk
  intro m p h r _
  have hm : 2 ≤ p.length := by omega
  exact @tilt_target (DiskGroup p r) (Labelled p.length r) _ (DiskGroup.action p r) input
    (disk_fg p r) inferInstance (DiskGroup.domain p r hm) (DiskGroup.covered p r hm)

theorem divisibility_of_harmonic (input : HarmonicTilts)
    {k H V : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V] [IsSimpleModule H V] :
    Module.finrank k V ∣ Module.finrank k H :=
  divisibility_of_tilts (sphere_of_harmonic input)

end SphereIntegrality
end
