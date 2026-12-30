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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocStack

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
  {x : Local t r S} {y : Local s r S} {p : Framed t r S} {q : Framed s r S}

section
variable {x' : Local t r S} {y' : Local s r S} {p' : Framed t r S} {q' : Framed s r S}

omit [NeZero r] in
theorem product_comp {u v w : Framed t r S} {u' v' w' : Framed s r S}
    (a : u ⟶ v) (b : u' ⟶ v') (c : v ⟶ w) (d : v' ⟶ w') :
    productMap J a b ≫ productMap J c d = productMap J (a ≫ c) (b ≫ d) :=
  (Sew.map_join J a b c d).symm

theorem normalize_product (b : Clutching.Normal (productFrame J (Clutching.frame x) (Clutching.frame y))) (c : Clutching.Normal (productFrame J (Clutching.frame x') (Clutching.frame y')))
    (f : x ⟶ x') (g : y ⟶ y')
    (u : Clutching.frame x ⟶ p) (v : Clutching.frame y ⟶ q)
    (u' : Clutching.frame x' ⟶ p') (v' : Clutching.frame y' ⟶ q')
    (a : p ⟶ p') (d : q ⟶ q')
    (h : frameHom _ _ f ≫ u' = u ≫ a) (k : frameHom _ _ g ≫ v' = v ≫ d) :
    frameHom _ _ (b.map c (productMap J (frameHom _ _ f) (frameHom _ _ g))) ≫ c.iso ≫ productMap J u' v' =
      (b.iso ≫ productMap J u v) ≫ productMap J a d := by
  rw [← Category.assoc,Clutching.Normal.map_iso,Category.assoc,Category.assoc]
  refine congrArg (b.iso ≫ ·) ?_
  rw [product_comp,product_comp,h,k]

end


variable {x' : Local t r T} {y' : Local s r T} {p' : Framed t r T} {q' : Framed s r T}

def viaPair (f : T ⟶ S) (u : p.pull f ⟶ p') (v : q.pull f ⟶ q') :
    (productFrame J p q).pull f ⟶ productFrame J p' q' :=
  eqToHom (product_pull J p q f) ≫ productMap J u v

omit [NeZero r] in
theorem viaPair_scale (f : T ⟶ S) (u : p.pull f ⟶ p') (v : q.pull f ⟶ q') (k : Moduli.Index n) :
    Framed.scale (viaPair J f u v) k =
      (line J k).role.eval (Framed.scale u) (Framed.scale v) := by
  rw [viaPair,scale_comp,scale_eqToHom,one_mul]
  rfl

theorem viaPair_rule (f : T ⟶ S) (a : x.pull f ⟶ x') (b : y.pull f ⟶ y') :
    (rule J r).via (x:=x) (y:=y) f a b =
      viaPair J f (reset x f ≫ frameHom _ _ a) (reset y f ≫ frameHom _ _ b) := by
  refine Framed.hom_ext fun k => ?_
  have e (c : Local t r S) (z : c.pull f ⟶ x') :
      Framed.scale (reset c f ≫ frameHom _ _ z) = Framed.scale (frameHom _ _ z) := by
    funext i
    simp only [reset,scale_comp,scale_eqToHom,one_mul]
  have g : Framed.scale (reset y f ≫ frameHom _ _ b) = Framed.scale (frameHom _ _ b) := by
    funext i
    simp only [reset,scale_comp,scale_eqToHom,one_mul]
  rw [viaPair_scale,e,g,Rule.via,scale_comp,scale_eqToHom,one_mul]
  rfl

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
