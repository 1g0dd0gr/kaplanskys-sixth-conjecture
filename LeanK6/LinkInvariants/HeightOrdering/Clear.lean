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
public import LeanK6.LinkInvariants.HeightOrdering.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

namespace Diagram

variable {A B D E : Port C}

def Clear (f : Diagram A B) : Prop :=
  ∀ i, Matches (f.atDepth i) (𝟙 (A.view (only i)))

theorem Clear.wires (A : Port C) : Clear (.wires A) := fun _ => Matches.refl _

theorem Clear.stack {f : Diagram A B} {g : Diagram B D}
    (h : f.Clear) (k : g.Clear) : (f.stack g).Clear := by
  intro i
  exact (h i).id_comp ((k i).trans (.id (h i).tgt))

theorem Clear.pair {f : Diagram A B} {g : Diagram D E}
    (h : f.Clear) (k : g.Clear) : (f.pair g).Clear :=
  fun i => (h i).both_id (k i)

theorem Clear.unique {f g : Diagram A B} (h : f.Clear) (k : g.Clear) :
    f.full = g.full :=
  ext fun i => ((h i).trans (k i).symm).eq

theorem Clear.id {f : Diagram A A} (h : f.Clear) : f.full = 𝟙 A.full :=
  h.unique (.wires _)

theorem Clear.commute {f : Diagram A B} {g : Diagram D E}
    {p : Diagram A D} {q : Diagram B E} (hp : p.Clear) (hq : q.Clear)
    (h : ∀ i, Matches (f.atDepth i) (g.atDepth i)) :
    f.full ≫ q.full = p.full ≫ g.full := by
  change (f.stack q).full = (p.stack g).full
  apply ext
  intro i
  have lhs := (h i).comp_id ((hq i).trans (.id (h i).tgt))
  have rhs := ((hp i).trans (.id (h i).src)).id_comp (Matches.refl (g.atDepth i))
  exact (lhs.trans rhs.symm).eq

theorem Clear.ordered {f : Diagram A B} (h : f.Clear) :
    ∀ᶠ n in Filter.atTop, ∃ (ha : A.view (wide n) = A.full) (hb : B.view (wide n) = B.full),
      f.full = (A.reorder B n ha hb fun i => (h i).tgt.symm).hom := by
  filter_upwards [Diagram.reorder (f := f) (g := .wires B)
    (fun i => (h i).trans (.id (h i).tgt.symm))] with n hn
  obtain ⟨ha, hb, _, _, e⟩ := hn
  refine ⟨ha,hb,?_⟩
  have hu : (B.reorder B n hb hb (fun _ => rfl)).hom = 𝟙 B.full := by
    simp [Port.reorder]
  change f.full ≫ (B.reorder B n hb hb (fun _ => rfl)).hom =
    (A.reorder B n ha hb fun i => (h i).tgt.symm).hom ≫ 𝟙 B.full at e
  rwa [hu, Category.comp_id, Category.comp_id] at e

end Diagram

end LeanK6.Divisibility.Layering
end

