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

public import LeanK6.Moduli.Stacks.StackMaps.Fiber
public import LeanK6.Moduli.Stacks.StackMaps.Morphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

structure RefinedArrow (A D : Presentation) {W : Affine} (p : Regular W (A.U.prod D.U))
    (K : Type) [CommRing K] [Algebra ℂ K] where
  u : W.Pt K
  v : W.Pt K
  a : A.R.Pt K
  d : D.R.Pt K
  source : Affine.pair (A.s.app a) (D.s.app d) = p.app u
  target : Affine.pair (A.t.app a) (D.t.app d) = p.app v

namespace RefinedArrow

abbrev space (A D : Presentation) {W : Affine} (p : Regular W (A.U.prod D.U)) : Affine :=
  Affine.fiber (p.cross p) ((A.s.cross D.s).pair (A.t.cross D.t))

variable {A D : Presentation} {W : Affine} {p : Regular W (A.U.prod D.U)}
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

def push (φ : K →ₐ[ℂ] L) (w : RefinedArrow A D p K) : RefinedArrow A D p L where
  u := Affine.push φ w.u
  v := Affine.push φ w.v
  a := Affine.push φ w.a
  d := Affine.push φ w.d
  source := by rw [← A.s.push_app,← D.s.push_app,← Affine.push_pair,w.source,p.push_app]
  target := by rw [← A.t.push_app,← D.t.push_app,← Affine.push_pair,w.target,p.push_app]

theorem agrees (x : (W.prod W).Pt K) (y : (A.R.prod D.R).Pt K) :
    (p.cross p).app x = ((A.s.cross D.s).pair (A.t.cross D.t)).app y ↔
    Affine.pair (A.s.app (Affine.left y)) (D.s.app (Affine.right y)) = p.app (Affine.left x) ∧
    Affine.pair (A.t.app (Affine.left y)) (D.t.app (Affine.right y)) = p.app (Affine.right x) := by
  conv_lhs => rw [← Affine.pair_proj x,← Affine.pair_proj y]
  rw [Regular.pair_app,Regular.cross_app,Regular.cross_app,Regular.cross_app,eq_comm,Affine.pair_inj]

def pack (w : RefinedArrow A D p K) : (space A D p).Pt K :=
  Affine.glue (Affine.pair w.u w.v) (Affine.pair w.a w.d)
    ((agrees _ _).mpr ⟨w.source,w.target⟩)

def unpack (z : (space A D p).Pt K) : RefinedArrow A D p K :=
  let x := Affine.left (Affine.forget z)
  let y := Affine.right (Affine.forget z)
  let e := (agrees x y).mp (Affine.compatible z)
  ⟨Affine.left x,Affine.right x,Affine.left y,Affine.right y,e.1,e.2⟩

@[simp] theorem unpack_pack (w : RefinedArrow A D p K) : unpack w.pack = w := rfl

@[simp] theorem pack_unpack (z : (space A D p).Pt K) : (unpack z).pack = z := by
  apply Subtype.ext
  funext i
  rcases i with (i|i)|(i|i) <;> rfl

def equiv (A D : Presentation) {W : Affine} (p : Regular W (A.U.prod D.U))
    (K : Type) [CommRing K] [Algebra ℂ K] :
    RefinedArrow A D p K ≃ (space A D p).Pt K where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack

theorem push_pack (φ : K →ₐ[ℂ] L) (w : RefinedArrow A D p K) :
    Affine.push φ w.pack = (push φ w).pack := by
  apply Subtype.ext
  funext i
  rcases i with (i|i)|(i|i) <;> rfl

theorem push_unpack (φ : K →ₐ[ℂ] L) (z : (space A D p).Pt K) :
    push φ (unpack z) = unpack (Affine.push φ z) := rfl

end RefinedArrow

end LeanK6.Divisibility.Algebraic
end
