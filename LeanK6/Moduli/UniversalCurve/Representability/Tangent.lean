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

public import LeanK6.Moduli.UniversalCurve.Representability.Dual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

open TrivSqZeroExt Data.Moving

variable {d : Data m S.unop} {l : Option (Fin m)} {i : Fin m} {A B : Distance m}

abbrev TangentSpace (p : AffineFiber (S:=S) d) :=
  {u : AffineFiber (S:=dual S) (overDual d) // center (S:=S) u = p}

abbrev MarkedTangent {S : Site} (d : Data m S.unop) (l : Option (Fin m)) :=
  TangentSpace (Universal.point (global (S:=S) d) l)

def markedEmbedding : Tangent d l ↪ MarkedTangent (S:=S) d l where
  toFun p := ⟨embed (S:=dual S) _ p.val,(center_embed p.val).trans
    ((congrArg _ p.property).trans (embed_marked _ l))⟩
  inj' _ _ h := Subtype.ext ((embed (S:=dual S) _).injective (congrArg Subtype.val h))

theorem finite_mark (h : Input d i A) :
    FiniteAt (Universal.point (global (S:=S) d) (some i)) A (d.read A.a i A.b) := by
  rw [← embed_marked]
  exact (finite_embed A (Data.Moving.marked d (some i)) _).mpr h.finite

theorem output_mark :
    NorthAt (Universal.point (global (S:=S) d) none) A 0 := by
  rw [← embed_marked]
  apply (north_embed A _ _).mpr
  rw [ReciprocalAt,Data.Moving.marked,zero_mul]

theorem finite_tangent (h : At d (some i) A) (v : S.unop) :
    FiniteAt (markedEmbedding (S:=S) (h.frame v)).val A
      (inl (d.read A.a i A.b) + inr v) :=
  (finite_embed (S:=dual S) A (h.lifts v).choose _).mpr (h.lifts v).choose_spec

theorem output_tangent (h : At d none A) (v : S.unop) :
    NorthAt (markedEmbedding (S:=S) (h.frame v)).val A (inr v) :=
  (north_embed (S:=dual S) A (h.lifts v).choose _).mpr (h.lifts v).choose_spec

theorem marked_surjective (h : At d l A) :
    Function.Surjective (markedEmbedding (S:=S) (d:=d) (l:=l)) := by
  intro u
  cases l with
  | some i =>
    have p : Input d i A := h
    obtain ⟨v,e⟩ := lift_finite (S:=S) u.val A _ (u.property.symm ▸ finite_mark p)
    refine ⟨h.frame v,Subtype.ext ?_⟩
    rw [← dual_read_eq p.finite] at e
    apply input_unique p.dual (x:=inr v) (fun _ _ => unit_near _ _) _ e
    rw [dual_read_eq p.finite]
    exact finite_tangent h v
  | none =>
    have p : Output d A := h
    obtain ⟨v,e⟩ := lift_reciprocal (S:=S) u.val A 0 (u.property.symm ▸ output_mark)
    rw [inl_zero,zero_add] at e
    exact ⟨h.frame v,Subtype.ext
      (output_unique p.dual (fun _ => unit_near _ _) (output_tangent h v) e)⟩

def compareMarked (h : At d l A) : Tangent d l ≃ MarkedTangent (S:=S) d l :=
  Equiv.ofBijective markedEmbedding ⟨markedEmbedding.injective,marked_surjective h⟩

def tangentFrame (h : At d l A) : S.unop ≃ MarkedTangent (S:=S) d l :=
  h.frame.trans (compareMarked h)

theorem transition (h : At d l A) (g : At d l B) (x : S.unop) :
    (tangentFrame (S:=S) g).symm (tangentFrame h x) = h.compare g x := by
  apply (tangentFrame (S:=S) g).injective
  rw [Equiv.apply_symm_apply]
  exact congrArg markedEmbedding
    (show h.frame x = g.frame (h.compare g x) by
      rw [At.compare,Equiv.trans_apply,Equiv.apply_symm_apply])

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
