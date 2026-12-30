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

public import LeanK6.Rigidity.Cohomology.Analytic.PointCriteria

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6. The integrality criterion on the analytic points of the compactification.
The point-space criterion using the intermediate extension is equivalent here to the
sheaf criterion on the graph.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open CategoryTheory
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace
open ColoredDisk ColoredDisk.FramedLifts Constituent Atlas LocalSystems.Edge SNC Derived
open Algebraic LocalSystems.Common LeanK6.SphereDescent
open scoped Classical

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 205000
set_option synthInstance.maxSize 7900
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (H : Integral ℂ J) (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))
  {r : ℕ} [NeZero r] (hr : T.curl ^ r = 1)
  (ordered : OrderedSemisimple e T p)
  (rigidSphere : Rigid (Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)))
  {D : InitialCompactification p h} {R : ResolvedCompactification D} (C : SchemeCoordinates R)

/-- The criterion restricted to the irreducible systems used in §4.6,
on the analytic points of this single resolved scheme. -/
def SchemeCoordinates.PointArithmetic : Prop :=
  ∀ (b : Piece e T hs p h y) (B : PieceCharts e T hs p h y b),
    Changes.algebra B (sphereBase p h y) = b.act →
    let W := B.pullback (sphereInvariantHomeo p h).symm.toContinuousMap
    BettiCriterion (V := ↥b.W) C.pointBoundary (characterBase p h y) W

theorem point_arithmetic_iff :
    C.PointArithmetic e T hs p h y ↔ R.Arithmetic e T hs p h y := by
  constructor
  · intro eg _ _ _ _ _ b B rep
    exact (C.criterion_iff (V := ↥b.W) _ _).mp (eg b B rep)
  · intro eg b B rep
    obtain ⟨sm, conn, compact, emb, dense⟩ := R.character_open
    exact (C.criterion_iff (V := ↥b.W) _ _).mpr (eg sm conn compact emb dense b B rep)

theorem point_arithmetic_of_integrality (proj : ResolutionCharts.HasProjectiveEmbedding R.π)
    (eg : BettiIntegrality) :
    C.PointArithmetic e T hs p h y := by
  intro b B _
  exact C.criterion_of_integrality (V := ↥b.W) _ _ proj eg

include H hr ordered rigidSphere in
/-- The geometric and cohomological hypotheses for integrality on the scheme hold for
every constituent and every atlas realizing it. -/
theorem point_sphere (b : Piece e T hs p h y)
    (B : PieceCharts e T hs p h y b) (rep : Changes.algebra B (sphereBase p h y) = b.act) :
    let W := B.pullback (sphereInvariantHomeo p h).symm.toContinuousMap
    BettiInputs (V := ↥b.W) C.pointBoundary (characterBase p h y) W := by
  intro W
  obtain ⟨marked, _, _, vanish, _⟩ := piece_model_sphere e T hs H p h y b
    hr R.L R.charts R.holomorphic ordered rigidSphere B rep
  have irr : Constituent.Extension.Irreducible (Changes.algebra B (sphereBase p h y)) := by
    rw [rep]
    exact Constituent.Extension.Simple.act_irred b
  have det : (Set.range (Adjoint.detChar (Changes.algebra B (sphereBase p h y)))).Finite := by
    rw [rep]
    exact piece_finite_determinant e T hs hr p h y ordered b
  let q := (sphereInvariantHomeo p h).symm
  have eq : q (characterBase p h y) = sphereBase p h y :=
    (sphereInvariantHomeo p h).symm_apply_apply _
  obtain ⟨lc, lce, ir, det', fw, fe, _, zero, _⟩ :=
    R.charts.reparam_inputs B q eq marked irr det vanish
  exact C.inputs_of_graph (V := ↥b.W) _ W lc lce ir det' fw fe zero

include H hr ordered rigidSphere in
theorem form_of_points (eg : C.PointArithmetic e T hs p h y)
    (b : Piece e T hs p h y) : ProjectiveForm b.act := by
  obtain ⟨B, rep⟩ := piece_system e T hs p h y b
  obtain ⟨lc, lce, ir, det, fw, fe, v⟩ :=
    point_sphere e T hs H p h y hr ordered rigidSphere C b B rep
  let q := (sphereInvariantHomeo p h).symm
  have eq : q (characterBase p h y) = sphereBase p h y :=
    (sphereInvariantHomeo p h).symm_apply_apply _
  rw [← rep]
  exact reparam_projective B q eq (eg b B rep lc lce ir det fw fe v)

include H hr ordered rigidSphere in
theorem lattice_of_points (eg : C.PointArithmetic e T hs p h y) :
    ∃ L : Submodule ℤ (invSpace (word e p).act), L.FG ∧
      Submodule.span ℂ (L : Set (invSpace (word e p).act)) = ⊤ ∧
      ∀ g, Set.BijOn (fullLinear e T hs p h y g) L L :=
  LocalSystems.Arithmetic.invariant_lattice_of_forms (full_split e T hs p h y ordered)
    (form_of_points e T hs H p h y hr ordered rigidSphere C eg)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
