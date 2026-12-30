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

public import LeanK6.LinkInvariants.AngularCoordinates.Matching
public import LeanK6.LinkInvariants.SphericalLinks.RibbonValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SphericalLinks
open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid StereoChange
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {A C : Type} [Finite C] {L : SphereLink C} {F : SphereFraming L} {color : C → A}
    {S : Stereo} {p : List A} {u : Script p p} {D E : FramedLink A} {X : Class A}

theorem annular_eq (q : Realizes S u D) :
    D = canonical (classOf (framing S u) (paint u)) :=
  q.closure.trans (Angular.faithful q.positive u)

theorem Diagram.eq (h : Diagram X D) : D = canonical X := by
  cases h with
  | planar q c => exact canonical_projection q c
  | annular q => exact annular_eq q

theorem Diagram.unique (h : Diagram X D) (g : Diagram X E) : D = E := h.eq.trans g.eq.symm

theorem diagram_iff : Diagram X D ↔ D = canonical X :=
  ⟨Diagram.eq,fun e => e.symm ▸ canonical_diagram X⟩

theorem diagrams_unique (X : Class A) : ∃! D, Diagram X D :=
  ⟨_,canonical_diagram X,fun _ h => h.eq⟩

theorem canonical_surjective (A : Type) : Function.Surjective (canonical (D := A)) := by
  intro D
  obtain ⟨X,h⟩ := all_diagrams D
  exact ⟨X,h.eq.symm⟩

theorem displays_iff : Displays F color D ↔ D = canonical (classOf F color) :=
  ⟨fun h => h.diagram.eq,fun e => .planar (planar_iff.mpr e)⟩

theorem planar_displays : Planar F color D ↔ Displays F color D :=
  planar_iff.trans displays_iff.symm

theorem represents_iff : Represents X D ↔ D = canonical X := by
  refine ⟨fun h => h.diagram.eq,fun e => ?_⟩
  subst D
  induction X using class_induction with
  | h F c => exact representative F c (displays_iff.mpr rfl)

theorem annular_planar (q : Realizes S u D) : Planar (framing S u) (paint u) D :=
  planar_iff.mpr (annular_eq q)

theorem same_representatives {M : SphereLink C} {G : SphereFraming M}
    (h : RibbonMotion F G) (c : C → A) : Displays F c = Displays G c := by
  funext D
  apply propext
  rw [displays_iff,displays_iff,motion_class h]

theorem canonical_closure (X : Class A) :
    ∃ (S : Stereo) (p : List A) (u : Script p p),
      Realizes S u (canonical X) ∧ canonical X = Closure.close u.draw ∧
      canonical X = canonical (classOf (framing S u) (paint u)) := by
  obtain ⟨S,p,u,h,e⟩ := (represents_iff.mpr (rfl : canonical X = canonical X)).braid
  exact ⟨S,p,u,h,e,annular_eq h⟩

end LeanK6.Divisibility.SphericalLinks
end

