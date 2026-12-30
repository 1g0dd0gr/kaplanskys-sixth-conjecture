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

public import LeanK6.Moduli.Stacks.StackMaps.Equivalence
public import LeanK6.Moduli.Stacks.Presentations.Points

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

structure Space where
  fiber : ∀ (K : Type) [CommRing K] [Algebra ℂ K], Type u
  [cat : ∀ (K : Type) [CommRing K] [Algebra ℂ K], Groupoid.{v} (fiber K)]
  pull : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L],
    (K →ₐ[ℂ] L) → fiber K ⥤ fiber L
  unit : ∀ (K : Type) [CommRing K] [Algebra ℂ K], pull (AlgHom.id ℂ K) ⟶ 𝟭 (fiber K)
  chain : ∀ {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M] (φ : K →ₐ[ℂ] L) (ψ : L →ₐ[ℂ] M),
    pull (ψ.comp φ) ⟶ pull φ ⋙ pull ψ

attribute [instance] Space.cat

structure Family (X : Space.{u,v}) (S : Affine) where
  obj : ∀ {K : Type} [CommRing K] [Algebra ℂ K], S.Pt K → X.fiber K
  base : ∀ {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →ₐ[ℂ] L) (x : S.Pt K), (X.pull φ).obj (obj x) ⟶ obj (Affine.push φ x)
  unit : ∀ {K : Type} [CommRing K] [Algebra ℂ K] (x : S.Pt K),
    base (AlgHom.id ℂ K) x = (X.unit K).app (obj x)
  chain : ∀ {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra ℂ M] (φ : K →ₐ[ℂ] L) (ψ : L →ₐ[ℂ] M) (x : S.Pt K),
    base (ψ.comp φ) x =
      (X.chain φ ψ).app (obj x) ≫ (X.pull ψ).map (base φ x) ≫ base ψ (Affine.push φ x)

namespace Family

variable {X : Space.{u,v}} {S : Affine} (F : Family X S)
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

def along (φ : K →ₐ[ℂ] L) (x : S.Pt K) (y : S.Pt L) (h : Affine.push φ x = y) :
    (X.pull φ).obj (F.obj x) ⟶ F.obj y :=
  F.base φ x ≫ eqToHom (congrArg F.obj h)

theorem along_refl (φ : K →ₐ[ℂ] L) (x : S.Pt K) :
    F.along φ x (Affine.push φ x) rfl = F.base φ x := Category.comp_id _

end Family

end LeanK6.Divisibility.Algebraic.Fibered
end
