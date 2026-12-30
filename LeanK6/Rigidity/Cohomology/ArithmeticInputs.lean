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

public import LeanK6.Rigidity.Cohomology.Monodromy
public import LeanK6.Rigidity.Cohomology.Constant
public import LeanK6.Rigidity.Cohomology.Uniqueness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Transport of arithmetic rigidity with trace-free coefficients. Precomposition of flat
sections with the coordinate homeomorphism induces the comparison on direct images on
the ambient compactification.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open LocalSystems.Edge Derived

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 115000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5600

variable {X Y Z V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {I : Type*} {j : C(X, Y)} {d : ℕ} (A : Boundary j d)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I) (e : Z ≃ₜ X) {o : X} {p : Z}

theorem reparam_inputs (eq : e p = o) (marked : A.Marked o D)
    (simple : Constituent.Extension.Irreducible (Changes.algebra D o))
    (det : (Set.range (Adjoint.detChar (Changes.algebra D o))).Finite)
    (zero : Subsingleton (First (directImage (D.changeGroup (endZero ℂ V)) j))) :
    let B := D.pullback e.toContinuousMap
    let E := B.changeGroup (endZero ℂ V)
    let R := A.reparam e
    let M := directImage E (j.comp e.toContinuousMap)
    ConstantOnCharts (localSystem B) V ∧
    ConstantOnCharts (localSystem E) (TraceFree ℂ V) ∧
    Constituent.Extension.Irreducible (Changes.algebra B p) ∧
    (Set.range (Adjoint.detChar (Changes.algebra B p))).Finite ∧
    R.JointFinite B ∧ R.JointFinite E ∧
    R.Deligne E M ∧ Subsingleton (Sheaf.H.{0} M 1) ∧
      ∀ L : Sh Y, R.Deligne E L → Nonempty (L ≅ M) ∧ Subsingleton (Sheaf.H.{0} L 1) := by
  intro B E R M
  have joint : R.JointFinite B := A.joint_reparam e D (A.joint_of_marked D o marked)
  have trace : R.JointFinite E := A.joint_reparam e (D.changeGroup (endZero ℂ V))
    (A.joint_trace_of_marked D o marked)
  have dir : M ≅ directImage (D.changeGroup (endZero ℂ V)) j :=
    (changeSource (D.changeGroup (endZero ℂ V)) j e).symm
  have zero' := first_iso dir zero
  have hol : Changes.algebra B p = (Changes.algebra D o).comp (pushHomeo e eq).toMonoidHom :=
    reparam_algebra D e eq
  refine ⟨flat_locally_constant B, flat_locally_constant E, ?_, ?_, joint, trace,
    R.directImage_deligne E (R.middle_of_joint E trace), zero', ?_⟩
  · rw [hol]
    exact irred_precompose _ _ simple
  · rw [hol]
    exact det_precompose _ _ det
  · intro L hL
    obtain ⟨u⟩ := R.deligne_iso E L hL
    exact ⟨⟨u⟩, first_iso u zero'⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
