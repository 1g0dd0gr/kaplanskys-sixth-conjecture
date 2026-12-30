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

public import LeanK6.Rigidity.Cohomology.Atlas
public import LeanK6.Rigidity.Cohomology.Extension.SheafEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open LocalSystems.Edge Derived

universe u v
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 1300
set_option maxRecDepth 5000

variable {X Y V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {I : Type v}
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d) (o : X)
  [FiniteDimensional ℂ V] [Nontrivial V] (B : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

/-- Sheaf cohomology of the trace-zero direct image for the powers and rigid summand in
the cocycle argument. -/
theorem derived_edge [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (marked : A.Marked o B)
    (s : Set (FundamentalGroup X o)) (a : Seen j o s) (r : ℕ)
    (N : Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : (FundamentalGroup X o ⧸ N) →* Module.End ℂ E) (rigid : Rigid ρ)
    (inc : Summand (Adjoint.adj (Changes.algebra B o)) (ρ.comp (QuotientGroup.mk' N))) :
    A.IsMiddle (B.changeGroup (endZero ℂ V)) ∧
      Subsingleton (First (directImage (B.changeGroup (endZero ℂ V)) j)) :=
  ⟨A.middle o B marked, trace_first B j o s a r N rels ord ρ rigid inc⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
