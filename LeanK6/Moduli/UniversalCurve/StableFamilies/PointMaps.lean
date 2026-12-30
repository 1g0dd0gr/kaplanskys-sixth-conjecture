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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.PullbackPoint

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

open ProjectiveLine

def raw (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) : space Y ⟶ curve hm d :=
  (realize hm d f p).val

theorem raw_base (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) :
    raw hm d f p ≫ π hm d = send f := (realize hm d f p).property

theorem raw_injective (f : Y ⟶ X) : Function.Injective (raw hm d f) :=
  Subtype.val_injective.comp (realize hm d f).injective

theorem raw_mark (f : Y ⟶ X) (i : Option (Fin m)) :
    raw hm d f (Data.Moving.point (Data.Moving.marked (imageOf d f) i)) =
      send f ≫ mark hm d i := congrArg Subtype.val (realize_mark hm d f i)

theorem raw_pull (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) (g : Z ⟶ Y) :
    send g ≫ raw hm d f p = raw hm d (g ≫ f)
      (Data.Moving.baseChange (imageOf d f) g.unop.hom.toRingHom p) :=
  congrArg Subtype.val (realize_pull hm d f p g)

theorem from_line (L : Relative (S:=X) (standard X.unop) d)
    (f : Y ⟶ X) (z : PLine Y.unop) (p : Data.Curve (imageOf d f))
    (h : L.eval f ((coordinate _).symm z) = p) :
    (ofPair f z).val ≫ morphism le_rfl hm (standard X.unop) d L = raw hm d f p :=
  (realize_map le_rfl hm (standard X.unop) d L f ((coordinate _).symm z)).trans
    (congrArg (raw hm d f) h)

theorem to_line (L : Relative (S:=X) d (standard X.unop))
    (f : Y ⟶ X) (p : Data.Curve (imageOf d f)) (z : PLine Y.unop)
    (h : L.eval f p = (coordinate _).symm z) :
    raw hm d f p ≫ morphism hm le_rfl d (standard X.unop) L = (ofPair f z).val :=
  (realize_map hm le_rfl d (standard X.unop) L f p).trans
    (congrArg (raw le_rfl (standard X.unop) f) h)

theorem coord_pull (f : Y ⟶ X) (g : Z ⟶ Y) (w : PLine Y.unop) :
    Data.Moving.baseChange (imageOf (standard X.unop) f) g.unop.hom.toRingHom
      ((coordinate _).symm w) =
    (coordinate (imageOf (standard X.unop) (g ≫ f))).symm (PLine.map g.unop.hom.toRingHom w) := by
  apply (coordinate ((imageOf (standard X.unop) f).push g.unop.hom.toRingHom)).injective
  rw [coordinate_map,Equiv.apply_symm_apply]
  exact (Equiv.apply_symm_apply (coordinate (imageOf (standard X.unop) (g ≫ f))) _).symm

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
