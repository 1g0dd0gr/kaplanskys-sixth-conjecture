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

public import LeanK6.Rigidity.Cohomology.Intermediate
public import LeanK6.Rigidity.Cohomology.Stable
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.LogModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 823–841, for the constituent of the spherical block, the doubled
coefficient and the trace-zero local system on a projective model.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open CategoryTheory
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open Algebraic
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 6200
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) (p : List (Fin n)) (h : 3 ≤ p.length)

section

variable (y : Special.SL (Fin p.length)) (b : Piece e T hs p h y)
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  {D : InitialCompactification p h} (L : LinearSystem p h D)
  {m : ℕ} (A : Boundary L.includeX m) (hol : L.Holomorphic A)
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))
  (rigid : Rigid (Adjoint.dualAction (doubleRoot e T hs hr p)))
  (B : PieceCharts e T hs p h y b) (rep : Changes.algebra B (sphereBase p h y) = b.act)

include H hr hol rep ordered rigidSphere in
/-- On this projective model, use its holomorphic coordinate discs and the regular
functions on the affine open to test the local system. -/
theorem piece_model_sphere :
    A.Marked (sphereBase p h y) B ∧
      TraceModel (V := ↥b.W) A B := by
  obtain ⟨I, seen⟩ := L.geometric_arcs A hol
  refine ⟨stable_marked e T hs p h y b hr A I B rep, trace_model (V := ↥b.W) A B ?_⟩
  exact piece_stable_sphere e T hs H p h y b hr A I (seen y) ordered rigidSphere B rep

include H hr hol rep ordered rigid in
theorem piece_model :
    A.Marked (sphereBase p h y) B ∧
      TraceModel (V := ↥b.W) A B :=
  piece_model_sphere e T hs H p h y b hr L A hol ordered
    (doubleSphereRoot_rigid e T hs H p h y hr rigid) B rep

end

/-- A common compactification of the spherical quotient, with vanishing
for every irreducible constituent and every choice of the auxiliary basepoint. -/
def VanishingModel : Prop :=
  ∃ (D : InitialCompactification p h) (L : LinearSystem p h D) (m : ℕ) (A : Boundary L.includeX m),
    L.Holomorphic A ∧ CompactSpace L.Space ∧ Topology.IsOpenEmbedding L.includeX ∧
    DenseRange L.includeX ∧ Transverse p h A ∧
    ∀ y : Special.SL (Fin p.length),
      Seen L.includeX (sphereBase p h y) (aroundSet p (framedSpherePush p h y)) ∧
      ∀ b : Piece e T hs p h y, ∃ B : PieceCharts e T hs p h y b,
        Changes.algebra B (sphereBase p h y) = b.act ∧ A.Marked (sphereBase p h y) B ∧
        TraceModel (V := ↥b.W) A B

variable {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : ∀ y : Special.SL (Fin p.length),
    Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))
  (rigid : Rigid (Adjoint.dualAction (doubleRoot e T hs hr p)))

include H hr ordered rigidSphere in
theorem vanishing_of_log_model_sphere (model : LogModel p h) : VanishingModel e T hs p h := by
  obtain ⟨D, L, m, A, hol⟩ := model
  obtain ⟨I, seen⟩ := L.geometric_arcs A hol
  obtain ⟨compact, emb, dense, _⟩ := L.proper_model
  refine ⟨D, L, m, A, hol, compact, emb, dense, I, fun y => ⟨seen y, ?_⟩⟩
  intro b
  obtain ⟨B, rep⟩ := piece_system e T hs p h y b
  exact ⟨B, rep, piece_model_sphere e T hs H p h y b hr L A hol ordered (rigidSphere y) B rep⟩

include H hr ordered rigid in
theorem vanishing_of_log_model (model : LogModel p h) : VanishingModel e T hs p h :=
  vanishing_of_log_model_sphere e T hs H p h hr ordered
    (fun y => doubleSphereRoot_rigid e T hs H p h y hr rigid) model

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
