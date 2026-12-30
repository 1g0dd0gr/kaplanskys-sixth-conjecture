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

public import LeanK6.SphereIntegrality.IntegralModels.Integral
public import LeanK6.SphereIntegrality.NumberFieldModels
public import LeanK6.Divisibility.Reduction
public import LeanK6.Rigidity.Cohomology.SchemeReductions

@[expose] public section
noncomputable section
namespace SphereIntegrality
open LeanK6.Divisibility LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open LeanK6.TraceBounds.AntipodeTrace LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart SphericalChart.Algebraic
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Common LocalSystems.Arithmetic FourFaces

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 8200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

def SphereTilts : Prop :=
  ∀ {α : Type} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) (r : ℕ) [NeZero r]
    (S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y))),
    aroundSet p (framedSpherePush p h y) ⊆ S →
    S ⊆ Group.conjugatesOfSet (aroundSet p (framedSpherePush p h y)) →
    ∀ {n : ℕ} [NeZero n] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
      [ProperSpace K] [CharZero K]
      (A : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →*
        Matrix (Fin n) (Fin n) K), LocalConditions A S r → HasTilts A S

theorem projective_with_determinant (input : SphereTilts)
    {α : Type} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y))}
    (sub : aroundSet p (framedSpherePush p h y) ⊆ S)
    (inside : S ⊆ Group.conjugatesOfSet (aroundSet p (framedSpherePush p h y)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {τ : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V}
    {r : ℕ} [NeZero r] (mem : Eligible S r τ)
    (det : (Set.range (Adjoint.detChar τ)).Finite) : ProjectiveForm τ := by
  let := quotient_fg p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  let : NeZero (Module.finrank ℂ V) := ⟨Module.finrank_pos.ne'⟩
  exact projective_of_tilts _ mem det
    (input p h y r S sub inside)

theorem projective_of_sphere_tilts (input : SphereTilts)
    {α : Type} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y))}
    (sub : aroundSet p (framedSpherePush p h y) ⊆ S)
    (inside : S ⊆ Group.conjugatesOfSet (aroundSet p (framedSpherePush p h y)))
    (gen : Subgroup.closure S = Subgroup.normalClosure (aroundSet p (framedSpherePush p h y)))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {τ : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V}
    {r : ℕ} [NeZero r] (mem : Eligible S r τ) : ProjectiveForm τ := by
  let := framed_index p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  exact projective_with_determinant input p h y sub inside mem (Eligible.determinant _ gen mem)

def IntegralMonodromy : Prop :=
  ∀ {α : Type} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (τ : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V)
    {r : ℕ} [NeZero r], Constituent.Extension.Irreducible τ →
    (Set.range (Adjoint.detChar τ)).Finite →
    (∀ t ∈ aroundSet p (framedSpherePush p h y), τ (t^r) = 1) →
    (∀ i, Adjoint.adj τ (framedSpherePush p h y (FramedLifts.mark p i)) = 1) →
    ∀ {Y : Type} [TopologicalSpace Y] {n : ℕ} {j : C(SphereSpace p h,Y)}
      (A : SNC.Boundary j n), Transverse p h A →
    ∀ (B : Atlas.Charts (SphereSpace p h) (V ≃ₗ[ℂ] V) (sphereNeighborhoods p h).Index),
      LocalSystems.Edge.Changes.algebra B (sphereBase p h y) = τ →
      adjointFirstZero (V := V) B j → ProjectiveForm τ

theorem integrality_of_tilts (input : SphereTilts) : IntegralMonodromy := by
  intro α p h y V _ _ _ _ τ r _ irr det pw mark Y _ n j A I B rep zero
  obtain ⟨S,_,sub,inside,gen⟩ :=
    framed_generators p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  exact projective_with_determinant input p h y sub inside
    (eligible_of_sphere_vanishing p h y τ irr pw mark sub inside gen A I B rep zero) det

theorem points_of_integrality (input : IntegralMonodromy)
    {J : Type} [Ring J] [HopfAlgebra ℂ J] {m : ℕ} {c : Fin m → ℕ}
    [∀ i, NeZero (c i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ c) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (p : List (Fin m)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
    {D : InitialCompactification p h} {R : ResolvedCompactification D}
    (C : SchemeCoordinates R) : C.PointArithmetic e T hs p h y := by
  refine MonodromyArithmetic.arithmetic_on_points e T hs p h y C ?_
  intro b B rep irr det zero
  obtain ⟨I,_⟩ := R.L.geometric_arcs R.charts R.holomorphic
  exact input p h y b.act irr det
    (constituent_power e T hs p h y b hr) (adjoint_frame e T hs p h y b)
    R.charts I B rep zero

theorem onSphere_of_integrality (input : IntegralMonodromy) : OnDoubles OnSphere := by
  intro H _ _ _ _ n d _ a ha m c _ e f _ _ _ _ _ _ _ p h r _ hr _ _ _ _ C _
  exact points_of_integrality input _ _ _ p h 1 hr C

theorem onSphere_of_tilts (input : SphereTilts) : OnDoubles OnSphere :=
  onSphere_of_integrality (integrality_of_tilts input)

theorem divisibility_of_tilts (input : SphereTilts)
    {K H V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module H V] [Module K V] [IsScalarTower K H V] [IsSimpleModule H V] :
    Module.finrank K V ∣ Module.finrank K H :=
  of_sphere_criterion (onSphere_of_tilts input)

end SphereIntegrality
end
