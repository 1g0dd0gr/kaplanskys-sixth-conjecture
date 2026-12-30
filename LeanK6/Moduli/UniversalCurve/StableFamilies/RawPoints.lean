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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.TwoLabels
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Represented

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace FamilyOf

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : Data m X.unop) (e : Data n X.unop)

def realize (f : Y ⟶ X) : Data.Curve (imageOf d f) ↪ At (π hm d) f :=
  (embed (S:=Y) (imageOf d f)).trans (points hm d f).symm.toEmbedding

theorem points_realize (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) :
    points hm d f (realize hm d f p) = embed (S:=Y) (imageOf d f) p :=
  (points hm d f).apply_symm_apply _

theorem realize_pull (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) (g : Z ⟶ Y) :
    (realize hm d f p).pull g = realize hm d (g ≫ f)
      (Data.Moving.baseChange (imageOf d f) g.unop.hom.toRingHom p) := by
  apply (points hm d (g ≫ f)).injective
  rw [points_pull,points_realize,points_realize,transport_embed]
  rfl

theorem realize_mark (f : Y ⟶ X) (i : Option (Fin m)) :
    realize hm d f (Data.Moving.point (Data.Moving.marked (imageOf d f) i)) =
      marked hm d f i := by
  apply (points hm d f).injective
  rw [points_realize,points_marked,embed_marked]

theorem realize_map (L : Relative (S:=X) d e) (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) :
    (realize hm d f p).val ≫ morphism hm hn d e L = (realize hn e f (L.eval f p)).val := by
  suffices (realize hm d f p).comp (morphism hm hn d e L) (over hm hn d e L) =
      realize hn e f (L.eval f p) from congrArg Subtype.val this
  apply (points hn e f).injective
  rw [applied,points_realize,points_realize,Relative.map_embed]
  rfl

theorem locally (f : Y ⟶ X) (u : At (π hm d) f) :
    ∃ P : Sieve Y, P ∈ etaleTopology Y ∧
    ∀ {Z : Site} (g : Z ⟶ Y), P g → ∃ p : Data.Curve (imageOf d (g ≫ f)),
      u.pull g = realize hm d (g ≫ f) p := by
  let a := points hm d f u
  refine ⟨available a,available_cover a,?_⟩
  intro Z g hg
  refine ⟨present a g hg,?_⟩
  apply (points hm d _).injective
  rw [points_pull,points_realize]
  exact display a g hg

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
