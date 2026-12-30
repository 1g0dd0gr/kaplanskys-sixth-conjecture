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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchFunctor
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductDescent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Pseudofunctor
namespace Rule
variable {A B : Atlas} [A.Prestack] [B.Prestack] (F : Rule A B m r)

def morphism : StrongTrans (Diagram.product A.diagram B.diagram) (roots m r).diagram where
  app u := (F.apply u.as.unop).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality {u v f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,(Diagram.product A.diagram B.diagram).map₂_id,
      (roots m r).diagram.map₂_id,id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id u := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change 𝟙 _ ≫ 𝟙 _ = (F.apply u.as.unop).map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _
    rw [(F.apply u.as.unop).map_id x,Category.id_comp,Category.id_comp]
  naturality_comp {u v w} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    let z := ((Diagram.product A.diagram B.diagram).map (f ≫ g)).toFunctor.obj x
    let t := (F.apply v.as.unop).obj (((Diagram.product A.diagram B.diagram).map f).toFunctor.obj x)
    change 𝟙 _ ≫ 𝟙 _ = (F.apply w.as.unop).map (𝟙 z) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (Section.pull (roots m r) g.as.unop).map (𝟙 t) ≫ 𝟙 _
    rw [(F.apply w.as.unop).map_id z,(Section.pull (roots m r) g.as.unop).map_id t]
    simp only [Category.id_comp]
    exact (Category.id_comp (𝟙 ((Section.pull (roots m r) g.as.unop).obj t))).symm

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
