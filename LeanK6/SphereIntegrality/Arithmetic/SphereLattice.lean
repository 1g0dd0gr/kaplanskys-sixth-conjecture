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

public import LeanK6.SphereIntegrality.Arithmetic.FrameApplication
public import LeanK6.SphereIntegrality.Arithmetic.FramedIndex
public import LeanK6.SphereIntegrality.Arithmetic.GeometricForm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Arithmetic rigidity for a constituent of the  sphere action

This applies the period comparison and the finite-field argument to the trace-free
direct image on the compactification. The geometric proof uses the same family of
finite framed tests for every constituent.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open LocalSystems.Common LocalSystems.Arithmetic
open scoped Classical
set_option maxHeartbeats 740000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 8300
set_option synthInstance.maxHeartbeats 190000

/-- Degree-one vanishing for the trace-free coefficients of an arbitrary system. -/
abbrev adjointFirstZero {X Y V : Type} {I : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (B : Atlas.Charts X (V ≃ₗ[ℂ] V) I) (j : C(X,Y)) : Prop :=
  Subsingleton (First (directImage (B.changeGroup (endZero ℂ V)) j))

section
variable {α V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (τ : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End ℂ V)
    [Nontrivial V] {r : ℕ} [NeZero r]
    (irr : Constituent.Extension.Irreducible τ)
    (pw : ∀ t ∈ aroundSet p (framedSpherePush p h y), τ (t^r) = 1)
    (mark : ∀ i, Adjoint.adj τ (framedSpherePush p h y (FramedLifts.mark p i)) = 1)
    {S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y))}
    (sub : aroundSet p (framedSpherePush p h y) ⊆ S)
    (inside : S ⊆ Group.conjugatesOfSet (aroundSet p (framedSpherePush p h y)))
    (gen : Subgroup.closure S = Subgroup.normalClosure (aroundSet p (framedSpherePush p h y)))

include irr pw mark sub inside gen in
theorem sphere_of_read {Y : Type} [TopologicalSpace Y] {m : ℕ}
    {j : C(SphereSpace p h,Y)} (A : Boundary j m) (I : Transverse p h A)
    (B : Atlas.Charts (SphereSpace p h) (V ≃ₗ[ℂ] V) (sphereNeighborhoods p h).Index)
    (rep : Changes.algebra B (sphereBase p h y) = τ)
    (zero : Subsingleton (First (directImage (B.changeGroup (endZero ℂ V)) j)))
    (data : Reductions S r V) : ProjectiveForm τ := by
  letI := sphereLocPath p h
  letI := spherePath p h
  letI := quotient_fg p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  letI := framed_index p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  refine form_of_derived A (sphereNeighborhoods p h) _ gen τ B irr ?_ rep ?_ zero data
  · intro t
    exact conjugate_powers τ pw t.val (inside t.property)
  intro P lin loc
  refine transverse_lift p h y P (test_restrictions sub P loc) (NeZero.pos r) ?_ ?_ A I
  · intro t ht
    exact (DFunLike.congr_fun lin _).trans
      (adjoint_scalar τ _ 1 ((pw t ht).trans (one_smul ℂ _).symm))
  intro i
  exact (DFunLike.congr_fun lin _).trans (mark i)

end

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
    (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

/-- The finite-field comparison, for finitely many choices of based loops
up to conjugacy and a prescribed common exponent. -/
def SphereReductions (r : ℕ) : Prop :=
  let M := aroundSet p (framedSpherePush p h y)
  ∃ S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y)), S.Finite ∧ M ⊆ S ∧ S ⊆ Group.conjugatesOfSet M ∧
    Subgroup.closure S = Subgroup.normalClosure M ∧
    ∀ b : Piece e T hs p h y, Reductions S r ↥b.W

theorem sphere_reductions {r : ℕ}
    (good : ∀ S : Set (FundamentalGroup (SphereSpace p h) (sphereBase p h y)), S.Finite →
      aroundSet p (framedSpherePush p h y) ⊆ S →
      S ⊆ Group.conjugatesOfSet (aroundSet p (framedSpherePush p h y)) →
      ∀ b : Piece e T hs p h y, Reductions S r ↥b.W) :
    SphereReductions e T hs p h y r := by
  obtain ⟨S,fin,sub,inside,gen⟩ :=
    framed_generators p (framedSpherePush p h y) (framedSpherePush_surjective p h y)
  exact ⟨S,fin,sub,inside,gen,good S fin sub inside⟩

variable {r : ℕ} [NeZero r] (pw : T.curl ^ r = 1)
    (good : SphereReductions e T hs p h y r)

include pw good

theorem sphere_form {Y : Type} [TopologicalSpace Y] {m : ℕ}
    {j : C(SphereSpace p h,Y)} (A : Boundary j m) (I : Transverse p h A)
    (b : Piece e T hs p h y) (B : PieceCharts e T hs p h y b)
    (rep : Changes.algebra B (sphereBase p h y) = b.act)
    (zero : adjointFirstZero (V := ↥b.W) B j) :
    ProjectiveForm b.act := by
  obtain ⟨S,_,sub,inside,gen,data⟩ := good
  exact sphere_of_read p h y b.act (Constituent.Extension.Simple.act_irred b)
    (constituent_power e T hs p h y b pw) (adjoint_frame e T hs p h y b)
    sub inside gen A I B rep zero (data b)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
