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

public import LeanK6.Moduli.RootStacks.Ratios.ResLaws

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable [Fact (2 ≤ m)] [NeZero r]

def idIso (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    restrictRoots m r (𝟙 S) ≅ 𝟭 (Roots m r S) :=
  NatIso.ofComponents (fun Z => resId Z) (by
    intro W Z p
    apply root_ext
    exact (Category.comp_id p.right).trans (Category.id_comp _).symm)

def compIso (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) (g : U ⟶ T) :
    restrictRoots m r (g ≫ f) ≅ restrictRoots m r f ⋙ restrictRoots m r g :=
  NatIso.ofComponents (fun Z => (resComp Z f g).symm) (by
    intro W Z p
    apply root_ext
    exact (Category.comp_id (show W.right.restrict (g ≫ f) ⟶ Z.right.restrict (g ≫ f) from p.right.restrict (g ≫ f))).trans (Category.id_comp _).symm)

theorem triangle_left (f : T ⟶ S) (Z : Roots m r S) :
    (compIso m r (𝟙 S) f).hom.app Z ≫ (restrictRoots m r f).map ((idIso m r S).hom.app Z) ≫
      𝟙 _ = 𝟙 _ := by
  apply root_ext
  let X := Z.right.restrict f
  exact (Category.id_comp (𝟙 X ≫ 𝟙 X)).trans (Category.id_comp _)

theorem triangle_right (f : T ⟶ S) (Z : Roots m r S) :
    (compIso m r f (𝟙 T)).hom.app Z ≫ (idIso m r T).hom.app (restrictData Z f) ≫
      𝟙 _ = 𝟙 _ := by
  apply root_ext
  let X := Z.right.restrict f
  exact (Category.id_comp (𝟙 X ≫ 𝟙 X)).trans (Category.id_comp _)

theorem pentagon (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (Z : Roots m r S) :
    (compIso m r (g ≫ f) h).hom.app Z ≫
    (restrictRoots m r h).map ((compIso m r f g).hom.app Z) ≫ 𝟙 _ ≫
    (compIso m r g h).inv.app (restrictData Z f) ≫ (compIso m r f (h ≫ g)).inv.app Z = 𝟙 _ := by
  apply root_ext
  let X := Z.right.restrict (h ≫ g ≫ f)
  change 𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X
  simp only [Category.id_comp]

open Pseudofunctor

def diagram (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Base ⥤ᵖ Cat.{1,1} :=
  pseudofunctorOfIsLocallyDiscrete (B:=Base) (C:=Cat.{1,1})
    (fun S => Cat.of (Roots m r S.as.unop))
    (fun f => (restrictRoots m r f.as.unop).toCatHom)
    (fun S => Cat.Hom.isoMk (idIso m r S.as.unop))
    (fun f g => Cat.Hom.isoMk (compIso m r f.as.unop g.as.unop))
    (by
      intro _ _ _ _ f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext Z
      exact pentagon f.as.unop g.as.unop h.as.unop Z)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext Z
      exact triangle_left f.as.unop Z)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext Z
      exact triangle_right f.as.unop Z)

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
