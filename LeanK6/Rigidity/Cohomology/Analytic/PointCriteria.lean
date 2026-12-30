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

public import LeanK6.Rigidity.Cohomology.Analytic.Boundary
public import LeanK6.Rigidity.Cohomology.Analytic.Integrality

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

section
variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] {I : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {j : C(X,Y)} {m : ℕ} (A : Boundary j m) (o : X) (W : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

/-- The integrality implication formulated with derived intermediate extension. -/
abbrev BettiCriterion : Prop :=
  let E := W.changeGroup (endZero ℂ V)
  let ρ := Changes.algebra W o
  ConstantOnCharts (localSystem W) V →
  ConstantOnCharts (localSystem E) (TraceFree ℂ V) →
  Constituent.Extension.Irreducible ρ → (Set.range (Adjoint.detChar ρ)).Finite →
  A.JointFinite W → A.JointFinite E → A.PeriodClasses E → ProjectiveForm ρ

/-- The hypotheses on an atlas in the integrality criterion. -/
abbrev BettiInputs : Prop :=
  let E := W.changeGroup (endZero ℂ V)
  let ρ := Changes.algebra W o
  ConstantOnCharts (localSystem W) V ∧
  ConstantOnCharts (localSystem E) (TraceFree ℂ V) ∧
  Constituent.Extension.Irreducible ρ ∧ (Set.range (Adjoint.detChar ρ)).Finite ∧
  A.JointFinite W ∧ A.JointFinite E ∧ A.PeriodClasses E

/-- The same hypotheses, independently of the choice of charts. -/
abbrev IntrinsicInputs : Prop :=
  let E := W.changeGroup (endZero ℂ V)
  let ρ := Changes.algebra W o
  ConstantOnCharts (localSystem W) V ∧
  ConstantOnCharts (localSystem E) (TraceFree ℂ V) ∧
  Constituent.Extension.Irreducible ρ ∧ (Set.range (Adjoint.detChar ρ)).Finite ∧
  FiniteAtBoundary j W ∧ FiniteAtBoundary j E ∧
  A.PeriodClasses E ∧ ∀ B : Boundary j m, B.PeriodClasses E

theorem inputs_intrinsic (h : BettiInputs A o W) : IntrinsicInputs A o W := by
  obtain ⟨lc, lce, ir, det, fw, fe, betti⟩ := h
  exact ⟨lc, lce, ir, det, (A.joint_intrinsic W).mp fw,
    (A.joint_intrinsic _).mp fe, betti, ((A.betti_iff_all _ fe).mp betti).2⟩

end

namespace SchemeCoordinates

variable {α : Type*} {p : List α} {h : 3 ≤ p.length} {D : InitialCompactification p h}
  {R : ResolvedCompactification D} (C : SchemeCoordinates R)
  {I V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (o : Character (invariantRing p h))
  (W : Atlas.Charts (Character (invariantRing p h)) (V ≃ₗ[ℂ] V) I)

theorem criterion_iff :
    BettiCriterion C.pointBoundary o W ↔ ExtensionCriterion R.characterBoundary o W := by
  constructor
  · intro eg
    unfold ExtensionCriterion
    intro E ρ lc lce ir det fw fe M a v
    have mw := (C.point_joint_iff W).mpr fw
    have me := (C.point_joint_iff E).mpr fe
    obtain ⟨u⟩ := R.characterBoundary.deligne_iso E M a
    apply eg lc lce ir det mw me
    exact (C.pointBoundary.betti_iff E (C.pointBoundary.middle_of_joint E me)).mpr
      ((C.point_first_iff E).mpr (first_iso u.symm v))
  · intro eg
    unfold BettiCriterion
    intro E ρ lc lce ir det fw fe v
    have mw := (C.point_joint_iff W).mp fw
    have me := (C.point_joint_iff E).mp fe
    have zero := (C.pointBoundary.betti_iff E (C.pointBoundary.middle_of_joint E fe)).mp v
    exact eg lc lce ir det mw me _
      (R.characterBoundary.directImage_deligne E (R.characterBoundary.middle_of_joint E me))
      ((C.point_first_iff E).mp zero)

theorem criterion_of_integrality (proj : ResolutionCharts.HasProjectiveEmbedding R.π)
    (eg : BettiIntegrality) : BettiCriterion C.pointBoundary o W := by
  unfold BettiCriterion
  intro E ρ lc lce ir det fw fe v
  obtain ⟨integral, smooth⟩ := SchemeCoordinates.smooth_affine R
  obtain ⟨_, conn, compact, _, dense⟩ := C.analytic_geometry
  exact eg (invariantRing p h) integral smooth conn R.Z R.π R.m R.proper proj R.smooth
    R.affineChart R.dense R.E R.snc R.support compact dense o V I W lc lce ir det
    ((C.pointBoundary.joint_intrinsic W).mp fw) ((C.pointBoundary.joint_intrinsic E).mp fe)
    ((C.pointBoundary.betti_iff_all E fe).mp v)

theorem inputs_of_graph :
    let E := W.changeGroup (endZero ℂ V)
    let ρ := Changes.algebra W o
    ConstantOnCharts (localSystem W) V →
    ConstantOnCharts (localSystem E) (TraceFree ℂ V) →
    Constituent.Extension.Irreducible ρ → (Set.range (Adjoint.detChar ρ)).Finite →
    R.characterBoundary.JointFinite W → R.characterBoundary.JointFinite E →
    Subsingleton (First (directImage E R.characterMap)) → BettiInputs C.pointBoundary o W := by
  intro E ρ lc lce ir det fw fe zero
  have me := (C.point_joint_iff E).mpr fe
  exact ⟨lc, lce, ir, det, (C.point_joint_iff W).mpr fw, me,
    (C.pointBoundary.betti_iff E (C.pointBoundary.middle_of_joint E me)).mpr
      ((C.point_first_iff E).mpr zero)⟩

end SchemeCoordinates
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
