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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Conjugate
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Atlas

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

variable {A D B : Presentation} {X Y Z : Space.{u,v}}
    {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

namespace PairMap

variable (F : PairMap X Y Z) (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))

def image (w : RefinedArrow A D R.p K) :
    (F.pair a.atlas b.atlas).obj (R.p.app w.u) ⟶ (F.pair a.atlas b.atlas).obj (R.p.app w.v) :=
  (F.map K).map ((a.decode w.a (congrArg Affine.left w.source) (congrArg Affine.left w.target)) ×ₘ
    (b.decode w.d (congrArg Affine.right w.source) (congrArg Affine.right w.target)))

theorem image_along (φ : K →ₐ[ℂ] L) (w : RefinedArrow A D R.p K) :
    inv ((F.pair a.atlas b.atlas).along φ _ _ (R.p.push_app φ w.u)) ≫
      (Z.pull φ).map (F.image a b c R w) ≫
      (F.pair a.atlas b.atlas).along φ _ _ (R.p.push_app φ w.v) =
        F.image a b c R (RefinedArrow.push φ w) := by
  rw [F.pair_along,F.pair_along,image,F.square]
  rw [← a.push_decode,← b.push_decode]
  rfl

def arrow (w : RefinedArrow A D R.p K) : B.R.Pt K :=
  c.encode (R.iso.conjugate (u:=w.u) (v:=w.v) (F.image a b c R w))

theorem arrow_push (φ : K →ₐ[ℂ] L) (w : RefinedArrow A D R.p K) :
    Affine.push φ (F.arrow a b c R w) = F.arrow a b c R (RefinedArrow.push φ w) := by
  rw [arrow,c.push_encode φ _ (R.z.push_app φ w.u) (R.z.push_app φ w.v),
    R.iso.push,F.image_along]
  rfl

def arrows : NaturalArrow A D B R.p where
  map := F.arrow a b c R
  natural := F.arrow_push a b c R

theorem unit_arrow (u : R.W.Pt K) :
    (F.arrows a b c R).app u u (A.e.app (Affine.left (R.p.app u)))
      (D.e.app (Affine.right (R.p.app u))) (ArrowTable.source_unit _)
      (ArrowTable.target_unit _) = B.e.app (R.z.app u) := by
  unfold NaturalArrow.app arrows
  dsimp only [arrow,image]
  rw [a.decode_id,b.decode_id]
  change c.encode (R.iso.conjugate (u:=u) (v:=u) ((F.map K).map (𝟙 _))) = _
  erw [(F.map K).map_id,R.iso.unit,c.encode_id]

end PairMap

end LeanK6.Divisibility.Algebraic.Fibered
end
