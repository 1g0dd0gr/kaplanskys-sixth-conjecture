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

public import LeanK6.SphereIntegrality.Arithmetic.FinitePatches
public import LeanK6.Rigidity.Cohomology.Reverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# From degree-one sheaf cohomology to local rigidity

The vanishing assumption is the first derived cohomology of the direct image. For a
period with principal restrictions to the tested cyclic subgroups, the geometric input
needed here is finite order of the lifted affine monodromy along the coordinate
meridians. No vanishing of the ordinary first cohomology of the open is required.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
open Atlas Geo Geo.SNC Geo.Derived Crossing
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 170000

universe u v
variable {X Y V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [AddCommGroup V] [Module ℂ V] {I : Type v}
    {o : X} {d : ℕ} {j : C(X,Y)} (A : Boundary j d)
    (U : Realize.Neighborhoods X) (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

include U

theorem principal_of_derived (P : Period ℂ (FundamentalGroup X o) V)
    (lin : P.T = Changes.algebra D o) (tor : FiniteMeridians P A)
    (zero : Subsingleton (First (directImage D j))) : P.Principal :=
  principal_of_sections P D j lin (small_loops U) A.emb
    (boundary_primitive P A tor) (fun W => cover_of_derived D j zero W)

theorem kernel_of_derived (s : Set (FundamentalGroup X o))
    (tor : ∀ P : Period ℂ (FundamentalGroup X o) V, P.T = Changes.algebra D o →
      Cochain.cls P ∈ Cochain.localKernel P.T (axes (fun _ : s => 1) (meridian s)) →
      FiniteMeridians P A)
    (zero : Subsingleton (First (directImage D j))) :
    Cochain.localKernel (Changes.algebra D o) (axes (fun _ : s => 1) (meridian s)) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let P := Cochain.rep (Changes.algebra D o) b
  change Cochain.cls P = 0
  exact (Cochain.class_zero P).mpr
    (principal_of_derived A U D P rfl (tor P rfl hx) zero)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
end
