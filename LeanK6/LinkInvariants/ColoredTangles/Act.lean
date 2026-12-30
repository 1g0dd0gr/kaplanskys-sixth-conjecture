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

public import LeanK6.LinkInvariants.ColoredTangles.Wrapper

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tints
open LeanK6.Statements.Links Ends Tangle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6200
set_option synthInstance.maxSize 7000
variable {C D : Type} {π : C → D}
    {a b c d x y z u v w : Ends D} {A B E F X Y Z U V W : Ends C}

open LinkPosition
variable {I : Type} {σ : Equiv.Perm I} {ξ η ζ : I → ℝ} {col : I → D}
  {k : I → ℤ} {es : List (Event I)} {e : Event I} {m : Move I}
  {f : I → Ends D} {g h : I → Ends C} {l r t : List I}
  {α β γ : I → C}

variable {i j : I}

theorem cup_form (hc : col i = col j) (ho : up σ η j = !up σ η i) :
    HEq (drawCup hc ho) (Tangle.cup (col i) (up σ η i)) := by
  unfold drawCup
  simp only [id_eq]
  apply shift₂_heq

theorem cap_form (hc : col i = col j) (ho : up σ η i = !up σ η j) :
    HEq (drawCap hc ho) (Tangle.cap (col j) (up σ η j)) := by
  unfold drawCap
  simp only [id_eq]
  apply shift₂_heq

theorem pass_form (hc : col i = col j) (ho : up σ η i = up σ η j) :
    HEq (drawPass hc ho) (wires (label σ η col i)) := by
  unfold drawPass
  simp only [id_eq]
  apply shift₂_heq

theorem primitive_fixed {p} (π : C → D) (u : Primitive σ η col m p) : Fixed π p := by
  cases u with
  | cup _ _ _ _ hc ho =>
    intro A B s t x y
    exact Fixed.retype (Backward.fixed (Backward.cup π _ _)) rfl
      (by simp only [block,label,hc,ho]) (cup_form hc ho).symm x y
  | cap _ _ _ _ hc ho =>
    intro A B s t x y
    exact Fixed.retype (Forward.fixed (Forward.cap π _ _))
      (by simp only [block,label,hc,ho]) rfl (cap_form hc ho).symm x y
  | straight _ _ _ _ hc ho =>
    intro A B s t x y
    exact Fixed.retype (Forward.fixed (Forward.wires π _))
      rfl (by simp only [block,label,hc,ho]) (pass_form hc ho).symm x y
  | over => exact Forward.fixed (Forward.over π _ _)
  | under => exact Forward.fixed (Forward.under π _ _)

theorem primitive_tint {p q} (v : ∀ i, π (α i) = col i)
    (u : Primitive σ η col m p) (w : Primitive σ η α m q) : Tint π p q := by
  cases u with
  | cup _ i j _ hc ho =>
    cases w with | cup _ _ _ _ hx _ =>
    exact (Tint.cup _ _ _ (v i)).retype rfl (by simp only [Move.tgt,block,label,hc,ho]) rfl
      (by simp only [Move.tgt,block,label,hx,ho]) (cup_form hc ho).symm (cup_form hx ho).symm
  | cap _ i j _ hc ho =>
    cases w with | cap _ _ _ _ hx _ =>
    exact (Tint.cap _ _ _ (v j)).retype (by simp only [Move.src,block,label,hc,ho]) rfl
      (by simp only [Move.src,block,label,hx,ho]) rfl (cap_form hc ho).symm (cap_form hx ho).symm
  | straight _ i j _ hc ho =>
    cases w with | straight _ _ _ _ hx _ =>
    exact (Tint.wires (.one _ _ _ (v i))).retype rfl (by simp only [Move.tgt,block,label,hc,ho]) rfl
      (by simp only [Move.tgt,block,label,hx,ho]) (pass_form hc ho).symm (pass_form hx ho).symm
  | over i j => cases w; exact .over (.one _ _ _ (v i)) (.one _ _ _ (v j))
  | under i j => cases w; exact .under (.one _ _ _ (v i)) (.one _ _ _ (v j))

end LeanK6.Divisibility.Tints
end

