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

public import LeanK6.LinkInvariants.ElementaryTangles.Sequence
public import LeanK6.LinkInvariants.Braiding.Letters
public import LeanK6.LinkInvariants.Braiding.TraceMove
public import LeanK6.LinkInvariants.Braiding.Partial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tokens
open Braiding Layering LeanK6.Statements.Links CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type} {a b c d x y z : Row C}


open Slabs

theorem cancel_return (t : C) (g : pos t ⟶ pos t) :
    traceR (a:=1) (b:=1) t (twist true t ≫ g ≫ twist false t) =
      traceR (a:=1) (b:=1) t g := by
  have u : cup t true ≫ (twist true t ⊚ 𝟙 (neg t)) =
      cup t true ≫ (𝟙 (pos t) ⊚ Turn.right true t false) := Turn.slide_cup true t true
  have v : (twist false t ⊚ 𝟙 (neg t)) ≫ cap t false =
      (𝟙 (pos t) ⊚ Turn.right false t false) ≫ cap t false := Turn.slide_cap false t false
  have e : Turn.right true t false ≫ Turn.right false t false = 𝟙 (neg t) :=
    Turn.cancel true t false
  unfold traceR
  erw [nil_both,nil_both,← pad_right (twist true t) (g ≫ _) _,
    ← pad_right g (twist false t) _,Category.assoc (twist true t ⊚ _),Category.assoc (g ⊚ _),
    ← Category.assoc (cup t true),u,v,Category.assoc (cup t true),
    ← Category.assoc (𝟙 (pos t) ⊚ Turn.right true t false),
    both_comp,Category.id_comp,Category.comp_id,← Category.assoc (g ⊚ _),both_comp,e,Category.comp_id]

theorem spherical (t : C) (g : pos t ⟶ pos t) :
    traceL (a:=1) (b:=1) t g = traceR (a:=1) (b:=1) t g := by
  have h := left_to_right (a:=1) (b:=1) t g
  erw [nil_cross,cross_nil,Category.id_comp,Category.id_comp,both_nil,nil_both] at h
  exact h.trans (cancel_return t g)

theorem trace_commute (s t : C) (f : pos s * a * pos t ⟶ pos s * b * pos t) :
    traceL (a:=a) (b:=b) s (traceR (a:=pos s*a) (b:=pos s*b) t f) =
    traceR (a:=a) (b:=b) t (traceL (a:=a*pos t) (b:=b*pos t) s f) := by
  unfold traceL
  erw [trace_pad,trace_after,trace_before,pad_pair (cup s false) a,pad_pair (cap s true) b]

theorem trace_commute_many (t : C) (p : List C)
    (g : pos t * a * row p ⟶ pos t * b * row p) :
    traceL (a:=a) (b:=b) t (traceEnds (a:=pos t*a) (b:=pos t*b) (upEnds p) g) =
    traceEnds (a:=a) (b:=b) (upEnds p) (traceL (a:=a*row p) (b:=b*row p) t g) := by
  induction p generalizing a b with
  | nil =>
    erw [trace_empty,trace_empty]
  | cons s p ih =>
    erw [trace_more (a:=pos t*a) (b:=pos t*b) s (upEnds p),trace_more (a:=a) (b:=b) s (upEnds p),trace_commute (a:=a) (b:=b) t s]
    exact congrArg (traceR (a:=a) (b:=b) s) (ih (a:=a*pos s) (b:=b*pos s) g)

theorem close_step (t : C) (p : List C) (g : row (t::p) ⟶ row (t::p)) :
    traceEnds (a:=1) (b:=1) (upEnds (t::p)) g =
      traceEnds (a:=1) (b:=1) (upEnds p) (traceL (a:=row p) (b:=row p) t g) := by
  erw [trace_more,← spherical t,trace_commute_many (a:=1) (b:=1) t p]

end LeanK6.Divisibility.Tokens
end

