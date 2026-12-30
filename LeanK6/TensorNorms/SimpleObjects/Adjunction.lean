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

public import LeanK6.TensorNorms.SimpleObjects.Ribbon

/-! # Rigidity as a bijection of the two trivalent Hom spaces -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
open LeanK6.Flag.TensorSlots LeanK6.Fusion
open scoped Kronecker

section Bend
variable {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem bend_entry (f : Matrix (A × B) C K) (a : A) (b : B) (c : C) :
    (closeLeft K B A * ((1 : Matrix A A K) ⊗ₖ f)) b (a,c) = f (a,b) c := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,closeLeft_apply,Matrix.one_apply]

theorem unbend_entry (f : Matrix B (A × C) K) (a : A) (b : B) (c : C) :
    (((1 : Matrix A A K) ⊗ₖ f) * openLeft K C A) (a,b) c = f b (a,c) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,openLeft_apply,Matrix.one_apply]

end Bend

namespace Legal
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  (h : Legal b hb hs) (U V W : Obj (t := t) b)

include h in
theorem opening_other : openLeft K W.V U.V ∈
    Maps W (tensor b hb U (tensor b hb (dual b hb hs U) W)) :=
  Maps.comp (Maps.comp (h (.assoc (.atom U) (.dual hs (.atom U)) (.atom W)))
    (Maps.tensor b hb (h (.cupLeft (.atom U))) (Maps.ident W))) (h (.lunitInv (.atom W)))

def bend (f : Maps W (tensor b hb U V)) : Maps (tensor b hb (dual b hb hs U) W) V :=
  ⟨_,
    Maps.comp (h.closing_left V U) (Maps.tensor b hb (Maps.ident (dual b hb hs U)) f.property)⟩

def unbend (f : Maps (tensor b hb (dual b hb hs U) W) V) : Maps W (tensor b hb U V) :=
  ⟨_,
    Maps.comp (Maps.tensor b hb (Maps.ident U) f.property) (h.opening_other U W)⟩

theorem bend_apply (f : Maps W (tensor b hb U V)) (a : U.V) (c : V.V) (e : W.V) :
    (h.bend U V W f).val c (a,e) = f.val (a,c) e :=
  bend_entry (A := U.V) (B := V.V) (C := W.V) f.val a c e

theorem unbend_apply (f : Maps (tensor b hb (dual b hb hs U) W) V)
    (a : U.V) (c : V.V) (e : W.V) : (h.unbend U V W f).val (a,c) e = f.val c (a,e) :=
  unbend_entry (A := U.V) (B := V.V) (C := W.V) f.val a c e

def adjunction : Maps W (tensor b hb U V) ≃ₗ[K] Maps (tensor b hb (dual b hb hs U) W) V where
  toFun := h.bend U V W
  invFun := h.unbend U V W
  left_inv f := by
    apply Subtype.ext
    ext ⟨a,c⟩ e
    rw [h.unbend_apply,h.bend_apply]
  right_inv f := by
    apply Subtype.ext
    ext c ⟨a,e⟩
    rw [h.bend_apply,h.unbend_apply]
  map_add' f g := by
    apply Subtype.ext
    ext c ⟨a,e⟩
    rw [h.bend_apply]
    change (f.val (a,c) e + g.val (a,c) e) =
      (h.bend U V W f).val c (a,e) + (h.bend U V W g).val c (a,e)
    rw [h.bend_apply,h.bend_apply]
  map_smul' z f := by
    apply Subtype.ext
    ext c ⟨a,e⟩
    rw [h.bend_apply]
    change z • f.val (a,c) e = z • (h.bend U V W f).val c (a,e)
    rw [h.bend_apply]

end Legal
end LeanK6.Simple
