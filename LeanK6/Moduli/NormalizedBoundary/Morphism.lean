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

public import LeanK6.Moduli.NormalizedBoundary.Groupoid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 128000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

open Pseudofunctor

def forget (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    StrongTrans (diagram m r) (roots m r).diagram where
  app u := (Object.forget m r u.as.unop).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality {u v f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,(diagram m r).map₂_id,
      (roots m r).diagram.map₂_id,id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id u := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    change 𝟙 _ ≫ 𝟙 _ = (Object.forget m r u.as.unop).map (𝟙 X) ≫ 𝟙 _ ≫ 𝟙 _
    rw [(Object.forget m r u.as.unop).map_id X,Category.id_comp,Category.id_comp]
  naturality_comp {u v w} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    let Y := ((diagram m r).map (f ≫ g)).toFunctor.obj X
    let Z := (Object.forget m r v.as.unop).obj (((diagram m r).map f).toFunctor.obj X)
    change 𝟙 _ ≫ 𝟙 _ = (Object.forget m r w.as.unop).map (𝟙 Y) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (Section.pull (roots m r) g.as.unop).map (𝟙 Z) ≫ 𝟙 _
    rw [(Object.forget m r w.as.unop).map_id Y,(Section.pull (roots m r) g.as.unop).map_id Z]
    simp only [Category.id_comp]
    exact (Category.id_comp (𝟙 ((Section.pull (roots m r) g.as.unop).obj Z))).symm

abbrev over (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) : Object m r S ⥤ Ambient m r S :=
  ((forget m r).app (.mk (op S))).toFunctor

theorem over_faithful : (over m r S).Faithful := Object.faithful

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
