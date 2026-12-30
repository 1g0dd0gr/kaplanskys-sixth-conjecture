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

public import LeanK6.Rigidity.SphereComparisons.Sp
public import LeanK6.ColoredSpheres.RibbonOperators.Loops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # Orientation duality for the full colored braid groupoid -/

noncomputable section

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.AntipodeTrace

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

/-- A product identification, its evaluation on the right and its induced
endomorphism. The composition and inverse laws use only these functions. -/
structure SectorData (k : Type*) (V : Type*) (D : Type*) (W : Type*) where
  operator : W → V → V
  assemble : V → D → W
  evaluate : D → V → k

section Groupoid

variable {k A B C D E F G I U : Type*}

structure SectorSquare (x : SectorData k A B C) (y : SectorData k D E F)
    (u : C ≃ F) (f : A ≃ D) (l : B ≃ E) : Prop where
  action : ∀ w z, y.operator (u w) (f z) = f (x.operator w z)
  factors : ∀ a b, u (x.assemble a b) = y.assemble (f a) (l b)
  pairing : ∀ b a, y.evaluate (l b) (f a) = x.evaluate b a

variable {x : SectorData k A B C} {y : SectorData k D E F} {z : SectorData k G I U}
  {u : C ≃ F} {f : A ≃ D} {l : B ≃ E}

theorem SectorSquare.cat {v : F ≃ U} {g : D ≃ G} {t : E ≃ I}
    (h : SectorSquare x y u f l) (h' : SectorSquare y z v g t) :
    SectorSquare x z (u.trans v) (f.trans g) (l.trans t) := by
  constructor
  · intro w a
    exact (h'.action (u w) (f a)).trans (congrArg g (h.action w a))
  · intro a b
    exact (congrArg v (h.factors a b)).trans (h'.factors (f a) (l b))
  · intro b a
    exact (h'.pairing (l b) (f a)).trans (h.pairing b a)

theorem SectorSquare.inv (h : SectorSquare x y u f l) :
    SectorSquare y x u.symm f.symm l.symm := by
  constructor
  · intro w a
    apply f.injective
    rw [← h.action, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro a b
    apply u.injective
    rw [Equiv.apply_symm_apply, h.factors, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro b a
    rw [← h.pairing, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Groupoid

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J))) (H : Integral k J)

local notation "V" => fun p => invSpace (Label.act (word e p))
local notation "W" => fun p => invSpace (Label.act (doubleWord e p))

local notation "D" => fun p => invSpace (Label.act (dualWord e p))

variable {p q r : List (Fin n)}

theorem adjacent_split {I : Type*} (l : ℕ) (s : List I) (h : l + 1 < s.length) :
    ∃ (P Q : List I) (i j : I), P.length = l ∧ s = P ++ i :: j :: Q := by
  induction l generalizing s with
  | zero =>
    match s with
    | [] | [_] => simp at h
    | i :: j :: Q => exact ⟨[], Q, i, j, rfl, rfl⟩
  | succ l ih =>
    cases s with
    | nil => simp at h
    | cons a s =>
      obtain ⟨P, Q, i, j, hp, rfl⟩ := ih s (Nat.lt_of_succ_lt_succ h)
      exact ⟨a :: P, Q, i, j, congrArg Nat.succ hp, rfl⟩

abbrev sectorData (p : List (Fin n)) : SectorData k (V p) (D p) (W p) where
  operator w z := invariantsToEndomorphisms e T hs H p w z
  assemble x y := (wordProductInvariants H e p).symm (x ⊗ₜ[k] y)
  evaluate y z := reversedInvariantsToDual e T hs H p y z

abbrev InvariantSectorSquare
    (u : W p ≃ₗ[k] W q) (f : V p ≃ₗ[k] V q) (l : D p ≃ₗ[k] D q) : Prop :=
  SectorSquare (sectorData e T hs H p) (sectorData e T hs H q)
    u.toEquiv f.toEquiv l.toEquiv

theorem InvariantSectorSquare_refl (s : List (Fin n)) :
    InvariantSectorSquare e T hs H (p:=s) (q:=s)
      (LinearEquiv.refl k (W s)) (LinearEquiv.refl k (V s)) (LinearEquiv.refl k (D s)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem InvariantSectorSquare_tagged (P Q : List (Fin n)) (i j : Fin n) :
    InvariantSectorSquare e T hs H
      (literalTaggedEdge_onInv (diagonal e) (T.doubled hs) P Q i j)
      (literalTaggedEdge_onInv (letter e) T P Q i j)
      (literalTaggedEdge_onInv (dualLetter e) (T.reverse hs) P Q i j) := by
  refine ⟨invariantsToEndomorphisms_tagged e T hs H P Q i j,
    wordProductInvariants_symm_tagged e T hs H P Q i j, fun y z => ?_⟩
  let f := literalTaggedEdge_onInv (letter e) T P Q i j
  let A := reversedInvariantsToDual e T hs H (P ++ i :: j :: Q) y
  have c := congrArg (fun a : Dual k (V (P ++ j :: i :: Q)) => a (f z)) (reversedInvariantsToDual_tagged e T hs H P Q i j y)
  exact c.trans (congrArg A (f.symm_apply_apply z))

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
