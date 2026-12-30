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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Cover
public import LeanK6.Moduli.Stacks.StacksOverSchemes.PairMap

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

variable {X Y Z : Space.{u,v}} {S T U W : Affine}
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

namespace Lift

variable {a : Family Z U} {b : Family Z S} {p : Regular W S} {z : Regular W U}
    (t : Lift a b p z)

def conjugate {u v : W.Pt K} (e : b.obj (p.app u) ⟶ b.obj (p.app v)) :
    a.obj (z.app u) ⟶ a.obj (z.app v) := t.app u ≫ e ≫ inv (t.app v)

theorem unit (u : W.Pt K) :
    t.conjugate (u:=u) (v:=u) (𝟙 _) = 𝟙 _ := by
  rw [conjugate,Category.id_comp,IsIso.hom_inv_id]

theorem comp {u v w : W.Pt K} (e : b.obj (p.app u) ⟶ b.obj (p.app v))
    (f : b.obj (p.app v) ⟶ b.obj (p.app w)) :
    t.conjugate (u:=u) (v:=w) (e ≫ f) =
      t.conjugate (u:=u) (v:=v) e ≫ t.conjugate (u:=v) (v:=w) f := by
  simp only [conjugate,Category.assoc,IsIso.inv_hom_id_assoc]

variable (φ : K →ₐ[ℂ] L)

theorem left (w : W.Pt K) :
    inv (a.along φ _ _ (z.push_app φ w)) ≫ (Z.pull φ).map (t.app w) =
      t.app (Affine.push φ w) ≫ inv (b.along φ _ _ (p.push_app φ w)) := by
  rw [IsIso.eq_comp_inv,Category.assoc,t.natural,IsIso.inv_hom_id_assoc]

theorem right (w : W.Pt K) :
    (Z.pull φ).map (inv (t.app w)) ≫ a.along φ _ _ (z.push_app φ w) =
      b.along φ _ _ (p.push_app φ w) ≫ inv (t.app (Affine.push φ w)) := by
  rw [IsIso.eq_comp_inv,Category.assoc,← t.natural,Functor.map_inv,IsIso.inv_hom_id_assoc]

theorem push {u v : W.Pt K} (e : b.obj (p.app u) ⟶ b.obj (p.app v)) :
    inv (a.along φ _ _ (z.push_app φ u)) ≫
      (Z.pull φ).map (t.conjugate (u:=u) (v:=v) e) ≫ a.along φ _ _ (z.push_app φ v) =
    t.conjugate (u:=Affine.push φ u) (v:=Affine.push φ v)
      (inv (b.along φ _ _ (p.push_app φ u)) ≫ (Z.pull φ).map e ≫ b.along φ _ _ (p.push_app φ v)) := by
  rw [conjugate,Functor.map_comp,Functor.map_comp,Category.assoc,
    ← Category.assoc, t.left]
  simp only [conjugate,Category.assoc,t.right]

end Lift

namespace PairMap

variable (F : PairMap X Y Z) (a : Family X S) (b : Family Y T) (φ : K →ₐ[ℂ] L)

theorem pair_along (x : (S.prod T).Pt K) (y : (S.prod T).Pt L) (h : Affine.push φ x = y) :
    (F.pair a b).along φ x y h =
      (F.base φ).app (a.obj (Affine.left x), b.obj (Affine.right x)) ≫ (F.map L).map
        (a.along φ _ _ (congrArg Affine.left h) ×ₘ b.along φ _ _ (congrArg Affine.right h)) := by
  subst y
  rw [Family.along_refl]
  simp only [Family.along,eqToHom_refl,Category.comp_id]
  rfl

theorem square {x y : X.fiber K} {t s : Y.fiber K} {x' y' : X.fiber L} {t' s' : Y.fiber L}
    (g : x ⟶ y) (h : t ⟶ s)
    (i : (X.pull φ).obj x ⟶ x') (j : (X.pull φ).obj y ⟶ y')
    (r : (Y.pull φ).obj t ⟶ t') (q : (Y.pull φ).obj s ⟶ s') :
    inv ((F.base φ).app (x,t) ≫ (F.map L).map (i ×ₘ r)) ≫
      (Z.pull φ).map ((F.map K).map (g ×ₘ h)) ≫
      (F.base φ).app (y,s) ≫ (F.map L).map (j ×ₘ q) =
    (F.map L).map
      ((inv i ≫ (X.pull φ).map g ≫ j) ×ₘ (inv r ≫ (Y.pull φ).map h ≫ q)) := by
  have n := (F.base φ).naturality (g ×ₘ h)
  simp only [Functor.comp_map] at n
  rw [IsIso.inv_comp_eq,← Category.assoc,n,Category.assoc,Category.assoc,
    ← Functor.map_comp,← Functor.map_comp]
  apply congrArg (fun f => (F.base φ).app (x,t) ≫ (F.map L).map f)
  exact Prod.ext (IsIso.hom_inv_id_assoc i _).symm (IsIso.hom_inv_id_assoc r _).symm

end PairMap

end LeanK6.Divisibility.Algebraic.Fibered
end
