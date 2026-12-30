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

public import LeanK6.Moduli.RootStacks.Permutations.Algebraic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v


open Set Topology
namespace Switch
variable {A D B : Presentation} {X Y Z : Space.{u,v}}
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
variable (F : PairMap X Y Z)


section
variable {U V W : Affine}

def rev (x : (U.prod V).Pt K) : (V.prod U).Pt K := Affine.pair (Affine.right x) (Affine.left x)

theorem rev_push (φ : K →ₐ[ℂ] L) (x : (U.prod V).Pt K) :
    Affine.push φ (rev x) = rev (Affine.push φ x) :=
  Affine.push_pair φ _ _

def exchange (p : Regular W (U.prod V)) : NaturalMap W (V.prod U) where
  app x := rev (p.app x)
  push_app φ x := by rw [rev_push,p.push_app]

variable (a : Family X U) (b : Family Y V)

def component (x : (U.prod V).Pt K) (y : (V.prod U).Pt K) (h : rev x = y) :
    (F.pair a b).obj x ⟶ (F.swap.pair b a).obj y :=
  eqToHom (congrArg (F.swap.pair b a).obj h)

theorem component_push (φ : K →ₐ[ℂ] L)
    (x : (U.prod V).Pt K) (y : (V.prod U).Pt K) (x' : (U.prod V).Pt L) (y' : (V.prod U).Pt L)
    (h : rev x = y) (hx : Affine.push φ x = x') (hy : Affine.push φ y = y') :
    inv ((F.pair a b).along φ x x' hx) ≫ (Z.pull φ).map (component F a b x y h) ≫
      (F.swap.pair b a).along φ y y' hy = component F a b x' y'
        (by rw [← hx,← hy,← rev_push,h]) := by
  subst y x' y'
  change inv ((F.pair a b).along φ x _ rfl) ≫ (Z.pull φ).map (𝟙 _) ≫
    (F.pair a b).along φ x _ rfl = 𝟙 _
  rw [CategoryTheory.Functor.map_id,Category.id_comp,IsIso.inv_hom_id]

end

theorem relates {p : A.U.Pt K} {q : D.U.Pt K} {x : (A.U.prod D.U).Pt K}
    {y : (D.U.prod A.U).Pt K} (h : Affine.pair p q = x) (k : Affine.pair q p = y) :
    rev x = y := by rw [← h,← k]; rfl

theorem component_natural (a : Chart A X) (b : Chart D Y)
    (x y : (A.U.prod D.U).Pt K) (x' y' : (D.U.prod A.U).Pt K) (r : A.R.Pt K) (t : D.R.Pt K)
    (h : Affine.pair (A.s.app r) (D.s.app t) = x)
    (k : Affine.pair (A.t.app r) (D.t.app t) = y)
    (l : Affine.pair (D.s.app t) (A.s.app r) = x')
    (m : Affine.pair (D.t.app t) (A.t.app r) = y') :
    (F.map K).map
      (a.decode r (congrArg Affine.left h) (congrArg Affine.left k) ×ₘ
       b.decode t (congrArg Affine.right h) (congrArg Affine.right k)) ≫
      component F a.atlas b.atlas y y' (relates k m) =
    component F a.atlas b.atlas x x' (relates h l) ≫ (F.swap.map K).map
      (b.decode t (congrArg Affine.left l) (congrArg Affine.left m) ×ₘ
       a.decode r (congrArg Affine.right l) (congrArg Affine.right m)) := by
  subst x y x' y'
  simp only [component,eqToHom_refl,Category.id_comp]
  exact Category.comp_id _

end Switch

end LeanK6.Divisibility.Algebraic.Fibered
end
