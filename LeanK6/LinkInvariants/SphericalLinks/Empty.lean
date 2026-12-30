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

public import LeanK6.LinkInvariants.SphericalLinks.Reading

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.SphericalLinks

open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid
open Set Filter Topology

open Tangle
variable {A C : Type} {p q : List A} [Finite C] {L : SphereLink C}
  {F : SphereFraming L} {color : C → A} {D : FramedLink A}

def noLines (hp : p = []) (hq : q = []) : Tangle A (Closure.ends p) (Closure.ends q) := by
  subst p q
  exact .wires _

theorem empty_script (u : Script p q) (hp : p = []) (hq : q = []) :
    Isotopic u.draw (noLines hp hq) := by
  induction u with
  | wires =>
    subst hp
    exact .refl _
  | push | positive | negative => contradiction
  | @cat p t q u v a b =>
    subst p q
    have e : t = [] := List.length_eq_zero_iff.mp u.length_eq.symm
    subst t
    exact (Isotopic.stack (a rfl rfl) (b rfl rfl)).trans (.wires_stack _)

theorem no_closure (u : Script ([] : List A) []) :
    Closure.close u.draw = FramedLink.none A := by
  have h : Isotopic u.draw (.wires .empty) := empty_script u rfl rfl
  apply Quot.sound
  change Isotopic (closed u.draw) (wires .empty)
  have w : Isotopic (u.draw ⊠ wires .empty) (wires (Ends.beside .empty .empty)) :=
    (Isotopic.beside h (.refl _)).trans (.wires_beside _ _)
  exact (Isotopic.stack ((Isotopic.stack (.refl (leftInv .empty)) w).trans (.stack_wires _))
    (.refl (left .empty))).trans (.inv_left _)

theorem empty_braid {S : Stereo} {u : Script p p} (h : Realizes S u D)
    (hc : IsEmpty (Pieces u)) : D = FramedLink.none A := by
  have e : p = [] := by
    cases p with
    | nil => rfl
    | cons a p => exact (hc.false (component (endsAt (code u)) ⟨0,by simp⟩)).elim
  subst p
  exact h.closure.trans (no_closure u)

theorem Displays.empty [IsEmpty C] (h : Displays F color D) : D = FramedLink.none A := by
  cases h with
  | planar h => exact h.empty
  | annular h => exact empty_braid h inferInstance

end LeanK6.Divisibility.SphericalLinks
end

