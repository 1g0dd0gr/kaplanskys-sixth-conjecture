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

public import LeanK6.ColoredSpheres.RibbonOperators.AdjacentRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Positive multidegree is preserved by cyclic shift and every chamber merger -/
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

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
variable {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "α" => fun p => Label.act (wordOf C p)
local notation "B" => DiskAlg C T
local notation "χ" => diskAct C T
local notation "π₀" => single C T
local notation "Pₘ" => pieces C T
local notation "Aₘ" => multiAction C T
local notation "F₄" => bundles C T
local notation "F₅" => chamber C T
local notation "A₄" => multiAction C T 3
local notation "A₅" => multiAction C T 4

open LeanK6.PeriodMaps.FourFaces
variable {d : I → ℕ}

theorem cycle_hits (i : (F₄).index) (hi : hits C T 3 d i) :
    hits C T 3 d (cycle C T i) := by
  obtain ⟨a,b,c,d'⟩ := i
  change List I at a b c d'
  obtain ⟨⟨ha,hb,hc,hd⟩,hh⟩ := hi
  refine ⟨⟨hd,ha,hb,hc⟩,Eq.trans ?_ hh⟩
  change tally (d' ++ (a ++ (b ++ c))) = tally (a ++ (b ++ (c ++ d')))
  funext t
  simp only [tally_append]
  ac_rfl

theorem merge_hits (i : (F₅).index) (hi : hits C T 4 d i) (b : Fin 5) :
    hits C T 3 d (merge C T i b) := by
  obtain ⟨a,b',c,d',e⟩ := i
  change List I at a b' c d' e
  obtain ⟨⟨ha,hb,hc,hd,he⟩,hh⟩ := hi
  have h {u v : List I} (hu : u ≠ []) : u ++ v ≠ [] := by simp [hu]
  fin_cases b
  · refine ⟨⟨h ha,hc,hd,he⟩,Eq.trans ?_ hh⟩
    change tally ((a ++ b') ++ (c ++ (d' ++ e))) = tally (a ++ (b' ++ (c ++ (d' ++ e))))
    rw [List.append_assoc]
  · refine ⟨⟨ha,h hb,hd,he⟩,Eq.trans ?_ hh⟩
    change tally (a ++ ((b' ++ c) ++ (d' ++ e))) = tally (a ++ (b' ++ (c ++ (d' ++ e))))
    rw [List.append_assoc]
  · refine ⟨⟨ha,hb,h hc,he⟩,Eq.trans ?_ hh⟩
    change tally (a ++ (b' ++ ((c ++ d') ++ e))) = tally (a ++ (b' ++ (c ++ (d' ++ e))))
    rw [List.append_assoc]
  · exact ⟨⟨ha,hb,hc,h hd⟩,hh⟩
  · refine ⟨⟨h he,hb,hc,hd⟩,Eq.trans ?_ hh⟩
    change tally ((e ++ a) ++ (b' ++ (c ++ d'))) = tally (a ++ (b' ++ (c ++ (d' ++ e))))
    funext t
    simp only [tally_append]
    ac_rfl

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

