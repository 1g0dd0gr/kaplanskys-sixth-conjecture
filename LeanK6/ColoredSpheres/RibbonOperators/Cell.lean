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

public import LeanK6.ColoredSpheres.RibbonOperators.Walk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Relations between adjacent braid operators as maps of the tagged direct family -/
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

abbrev Bundle := Σ p : List I, U p

def cell (p : List I) (x : U p) : Bundle C := ⟨p,x⟩

theorem cell_inj {p : List I} : Function.Injective (cell C p) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem cell_fst {p q : List I} {x : U p} {y : U q}
    (h : cell C p x = cell C q y) : p = q := congrArg Sigma.fst h

theorem cell_lift (i : I) {p q r : List I} (f : U p ≃ₗ[k] U q) (g : U p ≃ₗ[k] U r)
    (h : ∀ x, cell C q (f x) = cell C r (g x)) (z : U (i::p)) :
    cell C (i::q) (inside C i f z) = cell C (i::r) (inside C i g z) := by
  have hr := cell_fst C (h 0)
  subst r
  have he : f = g := LinearEquiv.ext fun x => cell_inj C (h x)
  rw [he]

theorem inside_cat (i : I) {p q r : List I} (f : U p ≃ₗ[k] U q) (g : U q ≃ₗ[k] U r) :
    inside C i (f.trans g) = (inside C i f).trans (inside C i g) :=
  LinearEquiv.lTensor_trans (C i).X g f

theorem inside_refl (i : I) (p : List I) :
    inside C i (LinearEquiv.refl k (U p)) = LinearEquiv.refl k (U (i::p)) :=
  LinearEquiv.lTensor_refl _ _

theorem edge_small (i : ℕ) (p : List I) (h : p.length ≤ i+1) (x : U p) :
    cell C (exchange i p) (edge C T i p x) = cell C p x := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] | [_] => rfl
    | _::_::_ => simp at h
  | succ i ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      have he := cell_lift C a (edge C T i p) (LinearEquiv.refl k (U p))
        (ih p (by rw [List.length_cons] at h; omega)) x
      rw [inside_refl] at he
      exact he

theorem edge_far (i j : ℕ) (h : i+1 < j) (p : List I) (x : U p) :
    cell C _ (edge C T i _ (edge C T j p x)) =
      cell C _ (edge C T j _ (edge C T i p x)) := by
  induction i generalizing j p with
  | zero =>
    obtain ⟨t,rfl⟩ : ∃ t, j = t+2 := ⟨j-2,by omega⟩
    match p with
    | [] | [_] => rfl
    | a::b::p =>
      apply congrArg (cell C (b::a::exchange t p))
      exact T.adjacent_tail (C a).act (C b).act (edge C T t p).toLinearMap x
  | succ i ih =>
    obtain ⟨j,rfl⟩ : ∃ t, j = t+1 := ⟨j-1,by omega⟩
    cases p with
    | nil => rfl
    | cons a p =>
      have he := cell_lift C a ((edge C T j p).trans (edge C T i _))
        ((edge C T i p).trans (edge C T j _)) (ih j (by omega) p) x
      rw [inside_cat,inside_cat] at he
      exact he

theorem edge_three (i : ℕ) (p : List I) (h : i+2 < p.length) (x : U p) :
    cell C _ (edge C T i _ (edge C T (i+1) _ (edge C T i p x))) =
      cell C _ (edge C T (i+1) _ (edge C T i _ (edge C T (i+1) p x))) := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] | [_] | [_,_] => simp at h
    | a::b::c::p =>
      apply congrArg (cell C (c::b::a::p))
      exact T.ybe (C a).act (C b).act (C c).act x
  | succ i ih =>
    cases p with
    | nil => simp at h
    | cons a p =>
      have he := cell_lift C a
        (((edge C T i p).trans (edge C T (i+1) _)).trans (edge C T i _))
        (((edge C T (i+1) p).trans (edge C T i _)).trans (edge C T (i+1) _))
        (ih p (by rw [List.length_cons] at h; omega)) x
      simp only [inside_cat] at he
      exact he

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

