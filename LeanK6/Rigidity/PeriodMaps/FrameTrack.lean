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

public import LeanK6.Rigidity.PeriodMaps.Marking
public import LeanK6.Rigidity.PeriodMaps.DiskTracks
public import LeanK6.ColoredSpheres.RibbonOperators.PairTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6800
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5500

/-! # Frame rotations in the disk before cutting

A marking of the center carries one whole consecutive list of leaves.
The inverse transport on that marking is the inverse of the full twist
on precisely that interval. Both the starting index and the number of
leaves are computed in the uncut word. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct InvariantIntegral
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

local notation "P" => pieces C T
local notation "U" => fun p => Label.X (wordOf C p)
local notation "R" => rows C T
local notation "F" => joinRows C T

def slot : ∀ m (i : (P m).index), ℕ → ℕ × ℕ
  | 0, p, _ => (0, (show List I from p).length)
  | _+1, ⟨p,_⟩, 0 => (0, (show List I from p).length)
  | m+1, ⟨p,i⟩, j+1 =>
    let u := slot m i j
    ((show List I from p).length + u.1, u.2)

def spinWord (m : ℕ) (i : (P m).index) (j n : ℕ) : Disk n :=
  (twist n (slot C T m i j).1 (slot C T m i j).2)⁻¹

variable (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (hC : ∀ i, (C i).act T.curl = 1)

include hs hC in
theorem frame_tracks (m : ℕ) (i : (P m).index) (j : ℕ) :
    ∃ f : U (R m i) ≃ₗ[k] U (R m i),
      Tracks C T (twist (R m i).length (slot C T m i j).1 (slot C T m i j).2) f ∧
      ∀ x, f.symm (F m i x) = F m i (frameSlot C T m i j x) := by
  induction m generalizing j with
  | zero =>
    change List I at i
    refine ⟨whole C T i, tracks_whole C T i, ?_⟩
    exact whole_rigid_inv C T hs hC i
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    change List I at p
    cases j with
    | zero =>
      refine ⟨mapJoin C (whole C T p) (LinearEquiv.refl k (U (R m i))),
        (tracks_whole C T p).postTwist (R m i) (by simp), ?_⟩
      intro z
      change U p ⊗[k] (P m).leaf i at z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        change (mapJoin C (whole C T p) (LinearEquiv.refl k (U (R m i)))).symm
          (F (m+1) (p,i) (x ⊗ₜ[k] y)) = F (m+1) (p,i)
            (TensorProduct.map ((wordOf C p).act T.curl) LinearMap.id (x ⊗ₜ[k] y))
        rw [← mapJoin_inv, joinRows_tmul, mapJoin_tmul, whole_rigid_inv C T hs hC,
          TensorProduct.map_tmul, joinRows_tmul]
        rfl
    | succ j =>
      obtain ⟨f,hf,eq⟩ := ih i j
      refine ⟨mapJoin C (LinearEquiv.refl k (U p)) f, hf.preTwist p, ?_⟩
      intro z
      change U p ⊗[k] (P m).leaf i at z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        change (mapJoin C (LinearEquiv.refl k (U p)) f).symm
          (F (m+1) (p,i) (x ⊗ₜ[k] y)) = F (m+1) (p,i)
            (TensorProduct.map LinearMap.id (frameSlot C T m i j) (x ⊗ₜ[k] y))
        rw [← mapJoin_inv, joinRows_tmul, mapJoin_tmul, eq,
          TensorProduct.map_tmul, joinRows_tmul]
        rfl

include hs hC in
theorem spin_tracks (m : ℕ) (i : (P m).index) (j n : ℕ) (hn : (R m i).length = n) :
    ∃ f : U (R m i) ≃ₗ[k] U (R m i), Tracks C T (spinWord C T m i j n) f ∧
      ∀ x, f (F m i x) = F m i (frameSlot C T m i j x) := by
  subst n
  obtain ⟨f,hf,h⟩ := frame_tracks C T hs hC m i j
  exact ⟨f.symm, hf.inv, h⟩

end LeanK6.PeriodMaps.Family
end
