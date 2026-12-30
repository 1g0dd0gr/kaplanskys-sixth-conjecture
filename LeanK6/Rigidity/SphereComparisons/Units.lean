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

public import LeanK6.Rigidity.SphereComparisons.SpherePadding
public import LeanK6.Rigidity.SphereComparisons.Determinant
public import LeanK6.Rigidity.Cohomology.Stable
public import LeanK6.SphereIntegrality.Arithmetic.Constituents

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6400
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6400

/-!
# Arithmetic rigidity of the sphere block

The result assumes boundary data for the compactification and the
integrality criterion for its local systems. The argument
establishes finite determinant and vanishing for the trace-zero summand,
assembles the lattices and passes to arbitrary words.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open LocalSystems.Common FourFaces

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)

section
variable (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

include hr in
theorem piece_finite_determinant (ordered : OrderedSemisimple e T p)
    (b : Piece e T hs p h y) : (Set.range (Adjoint.detChar b.act)).Finite := by
  exact finite_determinant p _ _ _ _ (framedSpherePush_surjective p h y)
    (full_read e T hs p h y) r (NeZero.ne r) (curlUnit_power e T hs hr)
    (artinAction_pow e T hs hr p) b.act
    (Classical.choice (splits (full_split e T hs p h y ordered) b))

/-- Invariant lattices over number fields for the irreducible constituents
on this compactification. -/
def ConstituentIntegrality {Y : Type} [TopologicalSpace Y] {m : ℕ}
    {j : C(SphereSpace p h, Y)} (A : Boundary j m) : Prop :=
  ∀ (b : Piece e T hs p h y) (B : PieceCharts e T hs p h y b),
    Changes.algebra B (sphereBase p h y) = b.act →
    (Set.range (Adjoint.detChar b.act)).Finite →
    A.Marked (sphereBase p h y) B →
    MiddleFirst (V := ↥b.W) A B →
    ProjectiveForm b.act

def TransverseBoundaryModel : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (m : ℕ) (j : C(SphereSpace p h, Y)) (A : Boundary j m),
    Transverse p h A ∧
    Seen j (sphereBase p h y) (aroundSet p (framedSpherePush p h y)) ∧
    ConstituentIntegrality e T hs p h y A

include H in
theorem piece_projective (ordered : OrderedSemisimple e T p)
    (rigid : Rigid (Adjoint.dualAction (doubleRoot e T hs hr p)))
    (geo : TransverseBoundaryModel e T hs p h y) (b : Piece e T hs p h y) :
    ProjectiveForm b.act := by
  obtain ⟨Y, top, m, j, A, I, seen, eg⟩ := geo
  letI := sphereLocPath p h
  letI := spherePath p h
  obtain ⟨B, rep⟩ := piece_system e T hs p h y b
  have marked := stable_marked e T hs p h y b hr A I B rep
  obtain ⟨middle, van⟩ := piece_stable e T hs H p h y b hr
    A I seen ordered rigid B rep
  exact eg b B rep (piece_finite_determinant e T hs hr p h y ordered b) marked ⟨middle, van⟩

include H in
theorem commonInvariantLattice (ordered : OrderedSemisimple e T p)
    (rigid : Rigid (Adjoint.dualAction (doubleRoot e T hs hr p)))
    (geo : TransverseBoundaryModel e T hs p h y) :
    ∃ L : Submodule ℤ (invSpace (word e p).act), L.FG ∧
      Submodule.span ℂ (L : Set (invSpace (word e p).act)) = ⊤ ∧
      ∀ g, Set.BijOn (fullLinear e T hs p h y g) L L :=
  LocalSystems.Arithmetic.invariant_lattice_of_forms (full_split e T hs p h y ordered)
    (piece_projective e T hs H hr p h y ordered rigid geo)

end

def HighComparison (m : ℕ) : Prop :=
  ∀ (w : List (Fin n)) (hw : 3 ≤ w.length), (∀ i, m ≤ tally w i) →
    OrderedSemisimple e T w ∧
    Rigid (Adjoint.dualAction (doubleRoot e T hs hr w)) ∧
    TransverseBoundaryModel e T hs w hw 1

include H in
theorem high_units (m : ℕ) (high : HighComparison e T hs hr m) :
    HighUnits e T hs m := by
  intro w hw count g
  obtain ⟨ordered, rigid, geo⟩ := high w hw count
  obtain ⟨L, fg, span, stable⟩ := commonInvariantLattice e T hs H hr w hw 1 ordered rigid geo
  exact lattice_eigen ⟨L, fg, span, stable g⟩

include H in
/-- Sphere eigenvalues under the geometric and arithmetic hypotheses of `HighComparison`. -/
theorem sphere_units (m : ℕ) (high : HighComparison e T hs hr m)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (g : FundamentalGroup (SphereSpace p h) (sphereBase p h y)) :
    UnitEigen (fullLinear e T hs p h y g) :=
  sphere_units_of_high e T hs H m (high_units e T hs H hr m high) p h y g

include H in
theorem disk_units [Nonempty (Fin n)]
    (m : ℕ) (high : HighComparison e T hs hr m)
    (p : List (Fin n)) (g : DiskBraids.colored p) :
    UnitEigen (artinAction e T p g) :=
  disk_units_of_high e T hs H m (high_units e T hs H hr m high) p g

include H in
theorem disk_traces [Nonempty (Fin n)]
    (m : ℕ) (high : HighComparison e T hs hr m)
    (p : List (Fin n)) (g : loops e T p) :
    IsIntegral ℤ (LinearMap.trace ℂ _ (fixedAction e T p g)) :=
  disk_traces_of_high e T hs H m (high_units e T hs H hr m high) p g

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
