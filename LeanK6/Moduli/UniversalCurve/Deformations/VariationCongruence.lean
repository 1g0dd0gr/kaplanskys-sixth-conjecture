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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationCover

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

def Congruent (p : A ⟶ space X) (F G : A ⟶ line S) (I : Ideal X.unop) : Prop :=
  ∀ {Y : Site} (u : space Y ⟶ A),
    (∀ a ∈ I, (toBase p u).unop.hom a = 0) → u ≫ F = u ≫ G

def Cell.ideal (c : Cell F G) (p : A ⟶ space X) (I : Ideal X.unop) : Ideal c.T.unop :=
  I.map (toBase p c.u).unop.hom.toRingHom

theorem Congruent.cell {I : Ideal X.unop} (h : Congruent p F G I) (k : Parallel F G)
    (c : Cell F G) : c.gap ∈ c.ideal p I := by
  let J := c.ideal p I
  let g : spec (c.T.unop ⧸ J) ⟶ c.T :=
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℂ J)).op
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (c.test k g).mp
  apply h
  intro a ha
  rw [toBase_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)

theorem congruent_of_cells {I : Ideal X.unop} (k : Parallel F G)
    (J : Set (Cell F G)) (cover : ∀ a, ∃ c ∈ J, a ∈ Set.range c.u.left)
    (h : ∀ c ∈ J, c.gap ∈ c.ideal p I) : Congruent p F G I := by
  intro Y u hu
  apply Models.separated (lifting_cover J u (fun t => cover _))
  rintro Z f ⟨c,hc,g,e⟩
  rw [← Category.assoc,← Category.assoc,e]
  apply (c.test k g).mpr
  have w : c.ideal p I ≤ RingHom.ker g.unop.hom.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change g.unop.hom ((toBase p c.u).unop.hom a) = 0
    rw [← toBase_apply,← e,toBase_apply,hu a ha,map_zero]
  exact w (h c hc)

theorem Congruent.bot (h : Congruent p F G ⊥) : F = G := by
  apply over_test
  intro Y u
  exact h u (by simp)

theorem congruent_top : Congruent p F G ⊤ := by
  intro Y u hu
  have h := hu 1 trivial
  rw [map_one] at h
  apply Models.separated (D:=⊥)
  · exact covers_etale _ _ (by
      intro q hq
      exact (hq.ne_top (Ideal.eq_top_of_isUnit_mem q (show 1 ∈ q by rw [h]; exact q.zero_mem) isUnit_one)).elim)
  intro Z f hf
  exact False.elim hf

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
