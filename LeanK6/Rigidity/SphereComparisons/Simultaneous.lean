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

public import LeanK6.Rigidity.SphereComparisons.Sectors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # Simultaneous lifts of a coloured disk braid -/

noncomputable section

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.AntipodeTrace

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J))) (H : Integral k J)

local notation "V" => fun p => invSpace (Label.act (word e p))
local notation "W" => fun p => invSpace (Label.act (doubleWord e p))

local notation "D" => fun p => invSpace (Label.act (dualWord e p))

variable {p q r : List (Fin n)}

theorem InvariantSectorSquare_pair {m : ℕ} (g : Disk m)
    (hp : p.length = m) (hg : shuffle m g p = q) :
    ∃ (u : (doubleWord e p).X ≃ₗ[k] (doubleWord e q).X)
      (f : (word e p).X ≃ₗ[k] (word e q).X)
      (l : (dualWord e p).X ≃ₗ[k] (dualWord e q).X)
      (hu : Tracks (p:=p) (q:=q) (diagonal e) (T.doubled hs) g u) (hf : Tracks (p:=p) (q:=q) (letter e) T g f)
      (hl : Tracks (p:=p) (q:=q) (dualLetter e) (T.reverse hs) g l),
      InvariantSectorSquare e T hs H (p:=p) (q:=q)
        (onInvEquiv _ _ u (hu.walk hp).equiv)
        (onInvEquiv _ _ f (hf.walk hp).equiv)
        (onInvEquiv _ _ l (hl.walk hp).equiv) := by
  induction g using disk_induction generalizing p q with
  | one =>
    rw [map_one, Equiv.Perm.one_apply] at hg
    subst q
    exact ⟨_, _, _, track_refl (diagonal e) (T.doubled hs) m p,
        track_refl (letter e) T m p, track_refl (dualLetter e) (T.reverse hs) m p,
      InvariantSectorSquare_refl e T hs H p⟩
  | atom i =>
    by_cases hi : i + 1 < m
    · obtain ⟨P, Q, c, d, hi', rfl⟩ := adjacent_split i p (by omega)
      subst i
      rw [shuffle_gen, switch_apply, ite_eq_left hp, exchange_pos] at hg
      subst q
      exact ⟨_, _, _,
        literalTaggedEdge_track (diagonal e) (T.doubled hs) P Q c d hp,
        literalTaggedEdge_track (letter e) T P Q c d hp,
        literalTaggedEdge_track (dualLetter e) (T.reverse hs) P Q c d hp,
        InvariantSectorSquare_tagged e T hs H P Q c d⟩
    · have h1 := (relations m).small i (by omega)
      rw [h1, map_one, Equiv.Perm.one_apply] at hg
      subst q
      rw [h1]
      exact ⟨_, _, _, track_refl (diagonal e) (T.doubled hs) m p,
        track_refl (letter e) T m p, track_refl (dualLetter e) (T.reverse hs) m p,
        InvariantSectorSquare_refl e T hs H p⟩
  | inv g ih =>
    have hq : q.length = m := by rw [← hg, shuffle_length, hp]
    have he : shuffle m g q = p := by rw [← hg, map_inv, perm_apply_inverse]
    obtain ⟨u, f, l, hu, hf, hl, h⟩ := ih (p:=q) (q:=p) hq he
    exact ⟨_, _, _, hu.inv, hf.inv, hl.inv, h.inv⟩
  | mul g t ih it =>
    rw [map_mul, Equiv.Perm.mul_apply] at hg
    obtain ⟨u, f, l, hu, hf, hl, h⟩ := it (p:=p) (q:=shuffle m t p) hp rfl
    obtain ⟨v, j, a, hv, hj, ha, h'⟩ := ih (p:=shuffle m t p) (q:=q) ((shuffle_length t p).trans hp) hg
    exact ⟨_, _, _, hu.cat hv, hf.cat hj, hl.cat ha, h.cat h'⟩

theorem InvariantSectorSquare_tracks {m : ℕ} {g : Disk m} (hp : p.length = m)
    {u : (doubleWord e p).X ≃ₗ[k] (doubleWord e q).X}
    {f : (word e p).X ≃ₗ[k] (word e q).X}
    {l : (dualWord e p).X ≃ₗ[k] (dualWord e q).X}
    (hu : Tracks (diagonal e) (T.doubled hs) g u) (hf : Tracks (letter e) T g f)
    (hl : Tracks (dualLetter e) (T.reverse hs) g l) :
    InvariantSectorSquare e T hs H
      (onInvEquiv _ _ u (hu.walk hp).equiv)
      (onInvEquiv _ _ f (hf.walk hp).equiv)
      (onInvEquiv _ _ l (hl.walk hp).equiv) := by
  obtain ⟨v, j, a, hv, hj, ha, h⟩ := InvariantSectorSquare_pair e T hs H (p:=p) (q:=q) g hp hu.labels
  have h₁ := hu.unique hv
  have h₂ := hf.unique hj
  have h₃ := hl.unique ha
  subst v
  subst j
  subst a
  exact h


end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
