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

public import LeanK6.Rigidity.PeriodMaps.DiskTracks
public import LeanK6.ColoredSpheres.RibbonOperators.Cluster

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6800
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5500

/-! # The two peripheral motions of a four-point center

The bare pair word subtracts both internal full twists. These identities
are on the uncut tensor, before invariants and before the disk quotient. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct InvariantIntegral Unpack
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)
local notation "F" => joinRows C T 3

def centralPair (a b c : List ι) (side : Bool) (n : ℕ) : DiskBraids.Disk n :=
  if side then barePair n 0 a.length b.length
  else barePair n a.length b.length c.length

theorem joinRows_four (a b c l : List ι)
    (z : U a ⊗[k] (U b ⊗[k] (U c ⊗[k] U l))) :
    F (a,b,c,l) z = group4 C a b c l z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul y z =>
      induction z using TensorProduct.inductionOn with
      | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
      | tmul z w =>
        rw [group4_apply]
        simp only [joinRows_tmul]
        rfl

theorem centralPair_tracks
    (hs : Function.Involutive (HopfAlgebra.antipode k («A» := J)))
    (hC : ∀ i, (C i).act T.curl = 1) (a b c l : List ι) (side : Bool)
    (n : ℕ) (hn : (rows C T 3 (a,b,c,l)).length = n) :
    ∃ f : U (rows C T 3 (a,b,c,l)) ≃ₗ[k] U (rows C T 3 (a,b,c,l)),
      Tracks C T (centralPair a b c side n) f ∧
      ∀ x, f (F (a,b,c,l) x) = F (a,b,c,l) (sourceTurn T (A a) (A b) (A c) side x) := by
  subst n
  refine ⟨twoCuts C T a b c l side, twoCuts_tracks C T a b c l side, ?_⟩
  intro x
  rw [joinRows_four, joinRows_four]
  exact twoCuts_action C T a b c l hs hC side x

end LeanK6.PeriodMaps.Family
end
