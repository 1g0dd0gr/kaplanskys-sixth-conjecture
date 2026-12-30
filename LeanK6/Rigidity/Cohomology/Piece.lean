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

public import LeanK6.Rigidity.Cohomology.Boundary
public import LeanK6.Rigidity.SphereComparisons.Sphere

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 823–841, for the constituent of the spherical block, the doubled
coefficient and the trace-zero local system.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 6200
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false


section
variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] {I : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {j : C(X,Y)} {m : ℕ} (A : Boundary j m) (B : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

/-- The finite-monodromy extension and its first sheaf cohomology. -/
abbrev MiddleFirst : Prop :=
  A.IsMiddle (B.changeGroup (endZero ℂ V)) ∧
  Subsingleton (First (directImage (B.changeGroup (endZero ℂ V)) j))

theorem first_of_rep [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (o : X) (τ : FundamentalGroup X o →* Module.End ℂ V)
    (marked : A.Marked o B) (rep : Changes.algebra B o = τ)
    (s : Set (FundamentalGroup X o)) (a : Seen j o s) (r : ℕ)
    (N : Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : (FundamentalGroup X o ⧸ N) →* Module.End ℂ E) (rigid : Rigid ρ)
    (inc : Summand (Adjoint.adj τ) (ρ.comp (QuotientGroup.mk' N))) :
    MiddleFirst A B := by
  subst τ
  exact A.derived_edge o B marked s a r N rels ord ρ rigid inc
end

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length)) (b : Piece e T hs p h y)
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  {Y : Type} [TopologicalSpace Y] {m : ℕ} {j : C(SphereSpace p h,Y)}
  (A : Boundary j m)
  (seen : Seen j (sphereBase p h y) (aroundSet p (framedSpherePush p h y)))
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))
  (B : PieceCharts e T hs p h y b) (rep : Changes.algebra B (sphereBase p h y) = b.act)


include H hr rep seen ordered rigidSphere in
theorem piece_marked_sphere (M : A.Marked (sphereBase p h y) B) :
    MiddleFirst (V := ↥b.W) A B := by
  letI := sphereLocPath p h
  letI := spherePath p h
  exact first_of_rep (V := ↥b.W) A B _ b.act M rep _ seen r
    (relations p r (framedSpherePush p h y)) le_rfl (fun t a => OrderedPowers.relation _ _ a)
    (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)) rigidSphere
    (doubleSphereRoot_piece e T hs H p h y hr ordered b)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
