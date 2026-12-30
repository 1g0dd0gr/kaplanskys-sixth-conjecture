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

public import LeanK6.ColoredSpheres.RelativeHomology.Bundle
public import LeanK6.ColoredSpheres.RelativeHomology.Lists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The selected nonempty degree component is stable under motions
of all complementary disks, even when the leaf order changes. -/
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
open FourFaces Selection Unpack
local notation "Pₘ" => pieces C T
local notation "F₊" => nonemptyPart C T

theorem alive_move (m : ℕ) {i j : (Pₘ m).index}
    {f : (Pₘ m).leaf i ≃ₗ[k] (Pₘ m).leaf j} (hf : f ∈ (Pₘ m).moves i j) :
    (alive C T m i ↔ alive C T m j) ∧ (rows C T m i).Perm (rows C T m j) := by
  have helper {x y : List I} (h : x.Perm y) : x ≠ [] ↔ y ≠ [] := by
    simpa only [ne_eq,List.length_eq_zero_iff] using
      (show x.length ≠ 0 ↔ y.length ≠ 0 from by rw [h.length_eq])
  induction m with
  | zero =>
    have hp := Walk.perm (C:=C) (T:=T) (p:=i) (q:=j) (f:=f) hf
    exact ⟨helper hp,hp⟩
  | succ m ih =>
    rcases i with ⟨p,i⟩
    rcases j with ⟨q,j⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := hf
    have hp := Walk.perm (C:=C) (T:=T) (p:=p) (q:=q) (f:=a) ha
    obtain ⟨he,hv⟩ := ih (i:=i) (j:=j) (f:=b) hb
    exact ⟨and_congr (helper hp) he,hp.append hv⟩

theorem hits_move (m : ℕ) (α : I → ℕ) {i j : (Pₘ m).index}
    {f : (Pₘ m).leaf i ≃ₗ[k] (Pₘ m).leaf j} (hf : f ∈ (Pₘ m).moves i j) :
    hits C T m α i ↔ hits C T m α j := by
  obtain ⟨he,hp⟩ := alive_move C T m hf
  rw [hits,hits,he,tally_perm.mpr hp]

end LeanK6.PeriodMaps.Family
