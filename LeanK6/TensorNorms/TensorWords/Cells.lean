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

public import LeanK6.TensorNorms.TensorWords.Assembly

/-! # The comparison of direct sums commutes with the inclusions and projections -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords.Assembly
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField LeanK6.Simple
open LeanK6.Flag.TensorSlots

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  {x : Slot ι → K} {n : ℕ} {U V : Fin n → Letter.{0} t x} (e : ∀ i, Iso (U i) (V i))

theorem inc_comm (i : Fin n) :
    (reindex e).iso.f * insertCell U i = insertCell V i * (e i).f := by
  have h := congrArg (· * (e i).f) ((reindex e).out_inc i)
  change (reindex e).iso.f * (insertCell U i * (e i).g) * (e i).f = _ at h
  rwa [Matrix.mul_assoc,Matrix.mul_assoc (insertCell U i),(e i).gf,Matrix.mul_one] at h

theorem proj_comm (i : Fin n) :
    (e i).f * removeCell U i = removeCell V i * (reindex e).iso.f := by
  have h := congrArg (· * (reindex e).iso.f) ((reindex e).proj_back i)
  change (e i).f * removeCell U i * (reindex e).iso.g * (reindex e).iso.f = _ at h
  rwa [Matrix.mul_assoc,(reindex e).iso.gf,Matrix.mul_one] at h

end LeanK6.AllWords.Assembly
