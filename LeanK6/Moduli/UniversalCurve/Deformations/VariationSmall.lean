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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationGerm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

def Small (p : A ⟶ space X) (F G : A ⟶ line S) : Prop :=
  ∀ r : X.unop, r ≠ 0 → Congruent p F G (Ideal.span {r})

theorem Small.divides (k : Small p F G) (h : Parallel F G) (c : Cell F G)
    (r : X.unop) (hr : r ≠ 0) :
    (toBase p c.u).unop.hom r ∣ c.gap := by
  have z := Congruent.cell (k r hr) h c
  rw [Cell.ideal,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at z
  exact z

theorem obtain_small {m : ℕ} [IsLocalRing X.unop] {hm : 2 ≤ m} {d : Data m X.unop}
    {F G : FamilyOf.curve (X:=X) hm d ⟶ line S}
    (h : Parallel F G) (ne : F ≠ G) (k : Small (FamilyOf.π hm d) F G) :
    ∃ β : X.unop, β ≠ 0 ∧ ∀ r : X.unop, r ≠ 0 → r ∣ β := by
  let p := FamilyOf.π (X:=X) hm d
  have : IsProper p.left := FamilyOf.proper hm d
  obtain ⟨a,u,e⟩ := bad_at_closed p h ne
  obtain ⟨c,t,rfl⟩ := h.cover a
  have v : c.u ≫ p = send (toBase p c.u) := (toBase_eq _ _).symm
  refine socle_of_model hm d c.u c.opened _ v c.gap t ?_ (bad_germ c t u) (k.divides h c)
  change (send (toBase p c.u)).left t = _
  rw [← v]
  exact e

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
