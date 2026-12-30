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

public import LeanK6.ColoredSpheres.RelativeHomology.FamilyTensor
public import LeanK6.ColoredSpheres.RibbonOperators.DiskAct
public import LeanK6.ColoredSpheres.RelativeHomology.Block

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The simultaneous quotient over all lengths and colors in each disk gives the
factorization of the four- and five-fold tensor maps for `DiskAlg`.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Family
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
variable {J : Type v} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "V₀" => fun p => Label.X (wordOf C p)
local notation "B" => DiskAlg C T
open Unpack

def disk : Pieces k where
  index := List I
  leaf p := (wordOf C p).X
  total := DiskAlg C T
  q := single C T
  moves := movesAt C T
  stay p := Walk.refl p
  pass := by
    intro p q f hf x
    exact single_move C T hf x

theorem disk_descends : Descends.{u,w} (disk C T) := by
  intro L hp hL F hF
  exact ⟨diskLift C T F hF,diskLift_single C T F hF,fun a ha =>
    disk_ext C T (fun p x => (ha p x).trans (diskLift_single C T F hF p x).symm)⟩

def pieces : ℕ → Pieces k
  | 0 => disk C T
  | m+1 => prod (disk C T) (pieces m)

theorem pieces_descend (m : ℕ) : Descends.{u,w} (pieces C T m) := by
  have hv : Descends.{u,w} (pieces C T m) ∧ Descends.{u,max u w} (pieces C T m) := by
    induction m with
    | zero => exact ⟨disk_descends C T,disk_descends C T⟩
    | succ m ih =>
      rw [pieces]
      exact ⟨descends_prod _ _ (disk_descends C T) ih.2 ih.1,
        descends_prod _ _ (disk_descends C T) ih.2 ih.2⟩
  intro M a b Φ
  exact hv.1 (M:=M) Φ

abbrev bundles : Pieces k := pieces C T 3
abbrev chamber : Pieces k := pieces C T 4

theorem bundles_total : (bundles C T).total = Payload k B 3 := rfl
theorem chamber_total : (chamber C T).total = Payload k B 4 := rfl

theorem bundles_q (p q r s : List I) :
    (bundles C T).q (p,q,r,s) =
      cast4 (single C T p) (single C T q) (single C T r) (single C T s) := rfl

end LeanK6.PeriodMaps.Family

