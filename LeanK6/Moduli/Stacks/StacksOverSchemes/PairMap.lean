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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Space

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

structure PairMap (X Y Z : Space.{u,v}) where
  map : ∀ (K : Type) [CommRing K] [Algebra ℂ K], (X.fiber K × Y.fiber K) ⥤ Z.fiber K
  base : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L), map K ⋙ Z.pull φ ⟶ (X.pull φ).prod (Y.pull φ) ⋙ map L
  unit : ∀ {K : Type} [CommRing K] [Algebra ℂ K] (x : X.fiber K × Y.fiber K),
    (base (AlgHom.id ℂ K)).app x ≫
      (map K).map ((X.unit K).app x.1 ×ₘ (Y.unit K).app x.2) = (Z.unit K).app ((map K).obj x)
  chain : ∀ {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M] (φ : K →ₐ[ℂ] L) (ψ : L →ₐ[ℂ] M)
    (x : X.fiber K × Y.fiber K),
    (base (ψ.comp φ)).app x ≫
      (map M).map ((X.chain φ ψ).app x.1 ×ₘ (Y.chain φ ψ).app x.2) =
    (Z.chain φ ψ).app ((map K).obj x) ≫ (Z.pull ψ).map ((base φ).app x) ≫
      (base ψ).app (((X.pull φ).prod (Y.pull φ)).obj x)

namespace PairMap

variable {X Y Z : Space.{u,v}} (F : PairMap X Y Z)
    {S T : Affine} (a : Family X S) (b : Family Y T)
    {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M]

theorem composite (φ : K →ₐ[ℂ] L) (ψ : L →ₐ[ℂ] M)
    (x : X.fiber K × Y.fiber K) (y : X.fiber L × Y.fiber L) (z : X.fiber M × Y.fiber M)
    (s : ((X.pull φ).prod (Y.pull φ)).obj x ⟶ y)
    (t : ((X.pull ψ).prod (Y.pull ψ)).obj y ⟶ z) :
    (F.base (ψ.comp φ)).app x ≫ (F.map M).map
      (((X.chain φ ψ).app x.1 ×ₘ (Y.chain φ ψ).app x.2) ≫
        ((X.pull ψ).prod (Y.pull ψ)).map s ≫ t) =
    (Z.chain φ ψ).app ((F.map K).obj x) ≫
      (Z.pull ψ).map ((F.base φ).app x ≫ (F.map L).map s) ≫
        (F.base ψ).app y ≫ (F.map M).map t := by
  have natural := (F.base ψ).naturality s
  simp only [Functor.comp_map] at natural
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,← Category.assoc,F.chain]
  simp only [Category.assoc]
  rw [← Category.assoc ((Z.pull ψ).map ((F.map L).map s)),natural,Category.assoc]

def pair : Family Z (S.prod T) where
  obj {K} _ _ q := (F.map K).obj (a.obj (Affine.left q),b.obj (Affine.right q))
  base {K L} _ _ _ _ φ q :=
    (F.base φ).app (a.obj (Affine.left q),b.obj (Affine.right q)) ≫
      (F.map L).map (a.base φ (Affine.left q) ×ₘ b.base φ (Affine.right q))
  unit := by
    intro K _ _ q
    rw [a.unit,b.unit]
    exact F.unit _
  chain := by
    intro K L M _ _ _ _ _ _ φ ψ q
    rw [a.chain,b.chain]
    exact F.composite φ ψ (a.obj (Affine.left q),b.obj (Affine.right q)) _ _
      (a.base φ (Affine.left q) ×ₘ b.base φ (Affine.right q))
      (a.base ψ (Affine.push φ (Affine.left q)) ×ₘ b.base ψ (Affine.push φ (Affine.right q)))

theorem pair_obj (q : (S.prod T).Pt K) :
    (F.pair a b).obj q = (F.map K).obj (a.obj (Affine.left q),b.obj (Affine.right q)) := rfl

theorem pair_base (φ : K →ₐ[ℂ] L) (q : (S.prod T).Pt K) :
    (F.pair a b).base φ q =
      (F.base φ).app (a.obj (Affine.left q),b.obj (Affine.right q)) ≫
        (F.map L).map (a.base φ (Affine.left q) ×ₘ b.base φ (Affine.right q)) := rfl

end PairMap

end LeanK6.Divisibility.Algebraic.Fibered
end

