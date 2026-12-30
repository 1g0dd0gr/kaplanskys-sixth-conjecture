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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchFrame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed

def frame (x : Local m r S) : Framed m r S :=
  ⟨tree x.index,(read x).frame⟩

def frameHom (x y : Local m r S) : (x ⟶ y) ≃ (frame x ⟶ frame y) :=
  Slice.Arrow.transport (read x) (read y)

variable {x y z : Local m r S}

@[simp] theorem frameHom_id (x : Local m r S) : frameHom x x (𝟙 x) = 𝟙 _ := rfl

@[simp] theorem frameHom_comp (a : x ⟶ y) (b : y ⟶ z) :
    frameHom x z (a ≫ b) = frameHom x y a ≫ frameHom y z b := rfl

@[simp] theorem frameHom_inv (a : x ⟶ y) :
    frameHom y x (inv a) = inv (frameHom x y a) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← frameHom_comp,IsIso.hom_inv_id,frameHom_id]

omit [Fact (2 ≤ m)] in
theorem frame_pull (x : Local m r S) (f : T ⟶ S) :
    (frame x).pull f = frame (x.pull f) :=
  congrArg (Framed.mk (tree x.index)) ((read x).frame_push f.unop.hom.toRingHom).symm

def reset (x : Local m r S) (f : T ⟶ S) : (frame x).pull f ⟶ frame (x.pull f) :=
  eqToHom (frame_pull x f)

@[simp] theorem reset_id (x : Local m r S) : reset x (𝟙 S) = 𝟙 (frame x) := rfl

@[simp] theorem reset_chain (x : Local m r S) (f : T ⟶ S) (g : U ⟶ T) :
    res g (reset x f) ≫ reset (x.pull f) g = reset x (g ≫ f) := by
  apply Framed.hom_ext
  intro k
  simp [reset]

theorem reset_natural (p : x ⟶ y) (f : T ⟶ S) :
    res f (frameHom x y p) ≫ reset y f =
      reset x f ≫ frameHom (x.pull f) (y.pull f) ((roots m r).map f p) := by
  apply Framed.hom_ext
  intro k
  simp only [reset,scale_comp,scale_eqToHom,mul_one,one_mul]
  rfl

def toFrame (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) : Local m r S ⥤ Framed m r S where
  obj := frame
  map := frameHom _ _

def fullFrame : (toFrame m r S).FullyFaithful where
  preimage {x y} a := (frameHom x y).symm a
  preimage_map {x y} a := (frameHom x y).symm_apply_apply a
  map_preimage {x y} a := (frameHom x y).apply_symm_apply a

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
