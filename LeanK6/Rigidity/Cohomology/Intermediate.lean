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

public import LeanK6.Rigidity.Cohomology.Stable
public import LeanK6.Rigidity.Cohomology.Uniqueness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 823–841, for the constituent of the spherical block, the doubled
coefficient and the trace-zero local system.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open CategoryTheory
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

abbrev TraceDeligne : Prop :=
  let E := B.changeGroup (endZero ℂ V)
  A.Deligne E (directImage E j) ∧
    ∀ M : Sh Y, A.Deligne E M → Nonempty (M ≅ directImage E j) ∧
      Subsingleton (Sheaf.H.{0} M 1)

/-- The extension, its ordinary cohomology and independence of representative. -/
abbrev TraceModel : Prop :=
  let E := B.changeGroup (endZero ℂ V)
  A.IsMiddle E ∧ A.Deligne E (directImage E j) ∧
    Subsingleton (First (directImage E j)) ∧
    ∀ M : Sh Y, A.Deligne E M → Nonempty (M ≅ directImage E j) ∧
      Subsingleton (Sheaf.H.{0} M 1)

theorem trace_model (h : MiddleFirst A B) : TraceModel A B := by
  obtain ⟨middle, vanish⟩ := h
  refine ⟨middle, A.directImage_deligne _ middle, vanish, ?_⟩
  intro M hM
  obtain ⟨iso⟩ := A.deligne_iso _ M hM
  exact ⟨⟨iso⟩, first_iso iso vanish⟩

theorem trace_deligne (h : MiddleFirst A B) : TraceDeligne A B :=
  ⟨(trace_model A B h).2.1, (trace_model A B h).2.2.2⟩

end

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length)) (b : Piece e T hs p h y)
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  {Y : Type} [TopologicalSpace Y] {m : ℕ} {j : C(SphereSpace p h,Y)}
  (A : Boundary j m) (I : Transverse p h A)
  (seen : Seen j (sphereBase p h y) (aroundSet p (framedSpherePush p h y)))
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))
  (rigid : Rigid (Adjoint.dualAction (doubleRoot e T hs hr p)))
  (B : PieceCharts e T hs p h y b) (rep : Changes.algebra B (sphereBase p h y) = b.act)

include H hr I rep seen ordered rigidSphere in
theorem piece_middle_extension_sphere :
    TraceDeligne (V := ↥b.W) A B :=
  trace_deligne (V := ↥b.W) A B
    (piece_stable_sphere e T hs H p h y b hr A I seen ordered rigidSphere B rep)

include H hr I rep seen ordered rigid in
theorem piece_middle_extension :
    TraceDeligne (V := ↥b.W) A B :=
  piece_middle_extension_sphere e T hs H p h y b hr A I seen ordered
    (doubleSphereRoot_rigid e T hs H p h y hr rigid) B rep

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
