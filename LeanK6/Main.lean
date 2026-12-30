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
public import LeanK6.SphereIntegrality.FamiliesOfForms.LocalIntegral

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 8400
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LeanK6.Divisibility

theorem integral_monodromy : IntegralMonodromy :=
  integrality_of_tilts Tilt.sphere_tilts

theorem on_sphere : OnDoubles OnSphere :=
  onSphere_of_integrality integral_monodromy

theorem divisibility
    {K H V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module K V] [IsScalarTower K H V] [IsSimpleModule H V] :
    Module.finrank K V ∣ Module.finrank K H :=
  of_sphere_criterion on_sphere

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Common LocalSystems.Arithmetic

theorem integral_monodromy_of_powers :
  ∀ {α : Type} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (τ : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V)
    {r : ℕ} [NeZero r], Constituent.Extension.Irreducible τ →
    (∀ t ∈ aroundSet p (framedSpherePush p h y), τ (t^r) = 1) →
    (∀ i, Adjoint.adj τ (framedSpherePush p h y (FramedLifts.mark p i)) = 1) →
    ∀ {Y : Type} [TopologicalSpace Y] {n : ℕ} {j : C(SphereSpace p h,Y)}
      (A : SNC.Boundary j n), Transverse p h A →
    ∀ (B : Atlas.Charts (SphereSpace p h) (V ≃ₗ[ℂ] V) (sphereNeighborhoods p h).Index),
      LocalSystems.Edge.Changes.algebra B (sphereBase p h y) = τ →
      adjointFirstZero (V := V) B j → ProjectiveForm τ := by
  intro α p h y V _ _ _ _ τ r _ irr pw mark Y _ n j A I B rep zero
  obtain ⟨S,_,sub,inside,gen⟩ :=
    framed_generators p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  let := framed_index p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  have hτ := eligible_of_sphere_vanishing p h y τ irr pw mark sub inside gen A I B rep zero
  exact integral_monodromy p h y τ irr (Eligible.determinant _ gen hτ) pw mark A I B rep zero

end SphereIntegrality
end
