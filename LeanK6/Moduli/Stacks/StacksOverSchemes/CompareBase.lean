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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Laws

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v
open scoped CategoryTheory.Prod

variable {A D B : Presentation} {X Y Z : Space.{u,v}} {F G : PairMap X Y Z}
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

structure Modification (F G : PairMap X Y Z) where
  map : ∀ (K : Type) [CommRing K] [Algebra ℂ K], F.map K ⟶ G.map K
  base : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L) (x : X.fiber K × Y.fiber K),
    (Z.pull φ).map ((map K).app x) ≫ (G.base φ).app x =
      (F.base φ).app x ≫ (map L).app (((X.pull φ).prod (Y.pull φ)).obj x)

namespace Modification

def identity (F : PairMap X Y Z) : Modification F F where
  map _ _ _ := 𝟙 _
  base φ x := by
    rw [NatTrans.id_app,CategoryTheory.Functor.map_id,Category.id_comp,NatTrans.id_app]
    exact (Category.comp_id _).symm

variable (η : Modification F G)

section Family

variable {S T : Affine} (a : Family X S) (b : Family Y T)

def component (x y : (S.prod T).Pt K) (h : x = y) :
    (F.pair a b).obj x ⟶ (G.pair a b).obj y :=
  (η.map K).app (a.obj (Affine.left x),b.obj (Affine.right x)) ≫
    eqToHom (congrArg (G.pair a b).obj h)

theorem component_push (φ : K →ₐ[ℂ] L)
    (x y : (S.prod T).Pt K) (x' y' : (S.prod T).Pt L) (h : x = y)
    (hx : Affine.push φ x = x') (hy : Affine.push φ y = y') :
    inv ((F.pair a b).along φ x x' hx) ≫ (Z.pull φ).map (η.component a b x y h) ≫
      (G.pair a b).along φ y y' hy = η.component a b x' y' (by rw [← hx,← hy,h]) := by
  subst y x' y'
  rw [IsIso.inv_comp_eq]
  simp only [component,eqToHom_refl,Category.comp_id,Family.along_refl]
  rw [F.pair_base,G.pair_base,← Category.assoc,η.base,
    Category.assoc,Category.assoc]
  exact congrArg (fun t => (F.base φ).app (a.obj (Affine.left x),b.obj (Affine.right x)) ≫ t)
    ((η.map L).naturality (a.base φ (Affine.left x) ×ₘ b.base φ (Affine.right x))).symm

end Family

theorem component_natural (a : Chart A X) (b : Chart D Y)
    (x y x' y' : (A.U.prod D.U).Pt K) (r : A.R.Pt K) (t : D.R.Pt K)
    (h : Affine.pair (A.s.app r) (D.s.app t) = x)
    (k : Affine.pair (A.t.app r) (D.t.app t) = y)
    (l : Affine.pair (A.s.app r) (D.s.app t) = x')
    (m : Affine.pair (A.t.app r) (D.t.app t) = y') :
    (F.map K).map
      (a.decode r (congrArg Affine.left h) (congrArg Affine.left k) ×ₘ
       b.decode t (congrArg Affine.right h) (congrArg Affine.right k)) ≫
      η.component a.atlas b.atlas y y' (k.symm.trans m) =
    η.component a.atlas b.atlas x x' (h.symm.trans l) ≫ (G.map K).map
      (a.decode r (congrArg Affine.left l) (congrArg Affine.left m) ×ₘ
       b.decode t (congrArg Affine.right l) (congrArg Affine.right m)) := by
  subst x y x' y'
  simp only [component,eqToHom_refl,Category.comp_id]
  exact (η.map K).naturality (a.decode r rfl rfl ×ₘ b.decode t rfl rfl)

end Modification
end LeanK6.Divisibility.Algebraic.Fibered
end
