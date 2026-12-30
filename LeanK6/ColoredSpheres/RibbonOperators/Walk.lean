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

public import LeanK6.ColoredSpheres.RibbonOperators.Join
public import LeanK6.ColoredSpheres.RibbonOperators.YBE
public import LeanK6.ColoredSpheres.RibbonOperators.Color

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Elementary colored walks and their equivariance -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids

def front (i j : I) (p : List I) : U (i::j::p) ≃ₗ[k] U (j::i::p) :=
  T.adjacent (C i).act (C j).act (U p)

theorem front_apply (i j : I) (p : List I) (x : (C i).X) (y : (C j).X) (z : U p) :
    front C T i j p (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      ∑ l, (C j).act (T.r l) y ⊗ₜ[k] ((C i).act (T.l l) x ⊗ₜ[k] z) :=
  T.adjacent_tmul _ _ _ _ _

inductive Walk : ∀ {p q : List I}, (U p ≃ₗ[k] U q) → Prop
  | refl (p : List I) : Walk (LinearEquiv.refl k (U p))
  | head (i j : I) (p : List I) : Walk (front C T i j p)
  | push (i : I) {p q : List I} {f : U p ≃ₗ[k] U q} : Walk f → Walk (inside C i f)
  | inv {p q : List I} {f : U p ≃ₗ[k] U q} : Walk f → Walk f.symm
  | cat {p q r : List I} {f : U p ≃ₗ[k] U q} {g : U q ≃ₗ[k] U r} :
      Walk f → Walk g → Walk (f.trans g)

abbrev Moves {p q : List (Fin n)} (f : (word e p).X ≃ₗ[k] (word e q).X) :=
  Walk (letter e) T (p:=p) (q:=q) f

variable {C T}
theorem Walk.perm {p q : List I} {f : U p ≃ₗ[k] U q} (h : Walk C T f) : p.Perm q := by
  induction h with
  | refl => exact List.Perm.refl _
  | head => exact List.Perm.swap _ _ _
  | push i _ ih => exact List.Perm.cons i ih
  | inv _ ih => exact ih.symm
  | cat _ _ h g => exact h.trans g

theorem Walk.equiv {p q : List I} {f : U p ≃ₗ[k] U q} (h : Walk C T f) :
    Equivariant (A p) (A q) f.toLinearMap := by
  induction h with
  | refl => intro g x; rfl
  | head i j p => exact T.adjacent_equiv (C i).act (C j).act (A p)
  | push i _ ih => exact inside_equiv C i _ ih
  | inv _ ih => exact equiv_symm _ _ _ ih
  | @cat p q r f g _ _ hf hg =>
    intro z x
    exact (congrArg g (hf z x)).trans (hg z (f x))

variable (C T)

theorem walk_of_perm {p q : List I} (h : p.Perm q) :
    ∃ f : U p ≃ₗ[k] U q, Walk C T f := by
  induction h with
  | nil => exact ⟨_,.refl _⟩
  | cons i _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,.push i hf⟩
  | swap i j p => exact ⟨_,.head j i p⟩
  | trans _ _ ih ig =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ig
    exact ⟨_,.cat hf hg⟩

def edge : ∀ (i : ℕ) (p : List I), U p ≃ₗ[k] U (exchange i p)
  | 0, [] => LinearEquiv.refl _ _
  | 0, [a] => LinearEquiv.refl _ _
  | 0, a::b::p => front C T a b p
  | _+1, [] => LinearEquiv.refl _ _
  | i+1, a::p => inside C a (edge i p)

theorem edge_walk (i : ℕ) (p : List I) : Walk C T (edge C T i p) := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] => exact .refl _
    | [_] => exact .refl _
    | a::b::p => exact .head _ _ _
  | succ i ih =>
    cases p with
    | nil => exact .refl _
    | cons a p => exact .push a (ih p)

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
