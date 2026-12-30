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

public import LeanK6.LinkInvariants.SphericalLinks.Canonical
public import LeanK6.LinkInvariants.PrismDecomposition.Whole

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

theorem canonical_injective (A : Type) : Function.Injective (canonical (D:=A)) :=
  Strands.canonical_injective_of Tints.refine_colors Prism.sound A

theorem canonical_bijective (A : Type) : Function.Bijective (canonical (D:=A)) :=
  ⟨canonical_injective A,canonical_surjective A⟩

def diagramEquiv (A : Type) : Class A ≃ FramedLink A :=
  Equiv.ofBijective _ (canonical_bijective A)

theorem canonical_eq_iff {Y : Class A} : canonical X = canonical Y ↔ X = Y :=
  (canonical_injective A).eq_iff

theorem Diagram.same_class {Y : Class A} (x : Diagram X D) (y : Diagram Y D) : X = Y :=
  (canonical_injective A) (x.eq.symm.trans y.eq)

theorem diagram_inverse : Diagram X D ↔ (diagramEquiv A).symm D = X := by
  rw [diagram_iff,Equiv.symm_apply_eq]
  rfl

theorem class_unique (D : FramedLink A) : ∃! X, Diagram X D :=
  ⟨(diagramEquiv A).symm D,diagram_inverse.mpr rfl,fun _ h => (diagram_inverse.mp h).symm⟩

theorem planar_complete {B : Type} [Finite B] {M : SphereLink B} {G : SphereFraming M}
    {a : B → A} (x : Planar F color D) (y : Planar G a E) :
    D = E ↔ classOf F color = classOf G a := by
  rw [planar_iff.mp x,planar_iff.mp y,canonical_eq_iff]

theorem alexander_in_chart (X : Class A) (h : S.Positive) :
    ∃ (p : List A) (u : Script p p), NoBends u.draw ∧ Realizes S u (canonical X) ∧
      X = classOf (framing S u) (paint u) := by
  obtain ⟨p,u,v,_,w⟩ := link_in_chart S h (canonical X)
  exact ⟨p,u,v,w,(canonical_injective A) (annular_eq w)⟩

theorem alexander (X : Class A) :
    ∃ (S : Stereo) (p : List A) (u : Script p p), Realizes S u (Closure.close u.draw) ∧
      X = classOf (framing S u) (paint u) := by
  obtain ⟨S,p,u,h,e,w⟩ := canonical_closure X
  exact ⟨S,p,u,e ▸ h,(canonical_injective A) w⟩

end LeanK6.Divisibility.SphericalLinks
end

