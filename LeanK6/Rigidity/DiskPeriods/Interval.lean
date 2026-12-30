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

public import LeanK6.Rigidity.DiskPeriods.Turns

@[expose] public section
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
open LeanK6.Statements.Boundary
open Module DiskBraids DiskBraids.Cable
open scoped TensorProduct
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 8100

namespace LeanK6.Divisibility.BoundaryRigidity.Disks
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J] [IsSemisimpleRing J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "Act" => fun p => Label.act (wordOf C p)
local notation "R" => rows C T
local notation "P" => pieces C T
local notation "dcut" => DiskBraids.Cable.cut C T

def factor (p : List ι) : End ℂ (U p) := (each C T p).back.comp (single C T p)

theorem factor_eqv (p : List ι) : Equivariant (Act p) (Act p) (factor C T p) := by
  intro j x
  exact (congrArg (each C T p).back (single_equiv C T p j x)).trans
    ((each C T p).eqv j _)

def onWord : ∀ m (i : (P m).index), End ℂ (U (R m i))
  | 0,i => factor C T i
  | m+1,⟨p,i⟩ => together C (factor C T p) (onWord m i)

theorem onWord_join (m : ℕ) (i : (P m).index) (z : (P m).leaf i) :
    onWord C T m i (joinRows C T m i z) =
      joinRows C T m i ((combine C T m i).back ((P m).q i z)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    change U p ⊗[ℂ] (P m).leaf i at z
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      change together C (factor C T p) (onWord C T m i)
        (joinOf C p (R m i) (x ⊗ₜ[ℂ] joinRows C T m i y)) = _
      rw [together_tmul,ih]
      rfl

variable (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ i, (C i).act T.curl = 1)
include hs hC

theorem first_blocks (m : ℕ) (i : (P m).index) (b : ℕ) (hb : b ≤ m)
    (p : List ι) (f : End ℂ (U p)) (hf : Equivariant (Act p) (Act p) f) :
    respects C T (p++R m i) (together C f (onWord C T m i)) 0 (p.length + dcut m i b) := by
  induction b generalizing m p with
  | zero =>
    rw [cut_zero,add_zero]
    exact respects_front C T hs hC f _ hf
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨q,i⟩ := i
      change List ι at q
      have h := ih m i (by omega) (p++q) (together C f (factor C T q))
        (together_eqv C f _ hf (factor_eqv C T q))
      rw [List.length_append,add_assoc] at h
      exact respects_change C T (List.append_assoc p q (R m i))
        (together_assoc C f (factor C T q) (onWord C T m i)) h

theorem interval (m : ℕ) (i : (P m).index) (a b : ℕ) (hab : a < b) (hb : b ≤ m) :
    respects C T (R m i) (onWord C T m i) (dcut m i a) (dcut m i b - dcut m i a) := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    obtain ⟨p,i⟩ := i
    change List ι at p
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero =>
        rw [cut_zero, Nat.sub_zero]
        exact first_blocks C T hs hC m i b (by omega) p _ (factor_eqv C T p)
      | succ a =>
        change respects C T (p++R m i) (together C (factor C T p) (onWord C T m i))
          (p.length + dcut m i a) (p.length + dcut m i b - (p.length + dcut m i a))
        rw [Nat.add_sub_add_left]
        exact respects_pre C T p _ (ih i a b (by omega) (by omega))

end LeanK6.Divisibility.BoundaryRigidity.Disks
