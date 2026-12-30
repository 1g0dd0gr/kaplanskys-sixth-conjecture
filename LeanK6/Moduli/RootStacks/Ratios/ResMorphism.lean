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

public import LeanK6.Moduli.RootStacks.Ratios.ResVertical

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000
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

open Pseudofunctor

structure Relative (A : Atlas) [A.Prestack] (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] where
  obj : ∀ S : Site, Section A S ⥤ Roots m r S
  res : ∀ {S T : Site} (f : T ⟶ S), Section.pull A f ⋙ obj T ≅ obj S ⋙ restrictRoots m r f
  plain : ∀ {S T : Site} (X : Section A S) (f : T ⟶ S), Vertical ((res f).hom.app X)

namespace Relative
variable {A : Atlas} [A.Prestack] (F : Relative A m r)

theorem unit (X : Section A S) :
    (F.res (𝟙 S)).hom.app X ≫ (idIso m r S).hom.app ((F.obj S).obj X) =
      (F.obj S).map (𝟙 X) ≫ 𝟙 _ ≫ 𝟙 _ := by
  rw [CategoryTheory.Functor.map_id]
  exact ((F.plain X _).comp (Vertical.one _)).unique
    ((Vertical.id _).comp ((Vertical.id _).comp (Vertical.id _)))

theorem comp (X : Section A S) (f : T ⟶ S) (g : U ⟶ T) :
    (F.res (g ≫ f)).hom.app X ≫ (compIso m r f g).hom.app ((F.obj S).obj X) =
      (F.obj U).map (𝟙 (X.restrict (g ≫ f))) ≫ 𝟙 _ ≫
      (F.res g).hom.app (X.restrict f) ≫ 𝟙 _ ≫
      (restrictRoots m r g).map ((F.res f).hom.app X) ≫ 𝟙 _ := by
  rw [CategoryTheory.Functor.map_id]
  exact ((F.plain X _).comp (Vertical.twice _ f g)).unique
    ((Vertical.id _).comp ((Vertical.id _).comp ((F.plain _ g).comp
      ((Vertical.id _).comp (((F.plain X f).pull g).comp (Vertical.id _))))))

def morphism : StrongTrans A.diagram (diagram m r) where
  app u := (F.obj u.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (F.res f.as.unop)
  naturality_naturality {u v f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,A.diagram.map₂_id,
      (diagram m r).map₂_id,id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id u := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    exact F.unit X
  naturality_comp {u v w} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    exact F.comp X f.as.unop g.as.unop

end Relative

def relative (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Relative (roots m r) m r where
  obj S := (classify m r S).functor
  res f := classifyRes m r f
  plain X f := Vertical.classify X f

def classifyMorphism (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    StrongTrans (roots m r).diagram (diagram m r) := (relative m r).morphism

theorem classifies (S : Base) : ((classifyMorphism m r).app S).toFunctor.IsEquivalence :=
  (classify m r S.as.unop).isEquivalence_functor

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
