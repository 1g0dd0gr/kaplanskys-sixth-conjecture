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

public import LeanK6.Rigidity.Cohomology.Depth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The increasing open filtration by complex codimension of the
normal-crossing strata. At each step a chart centered on the new
stratum meets the preceding open in precisely its deleted-center part.
-/

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Depth Set TopologicalSpace Topology
open scoped Classical

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : C(X,Y)} {d : ℕ} (A : Boundary j d)
  {J : Type} [Fintype J] [Nonempty J] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : Patch J F j)

def origin (J : Type) (F : Type*) [Zero F] : Poly J false × F :=
  (fun _ => ⟨0, by simp [window]⟩, 0)

theorem count_eq (z : Poly J false × F) (h : P.whole z ∉ Set.range j) :
    A.count ⟨P.whole z, h⟩ = depth z := by
  let y : ↥((Set.range j)ᶜ) := ⟨P.whole z, h⟩
  letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
  let t := origin (Fin (A.count y)) (smoothPart d (A.count y))
  have e : depth z = depth t :=
    depth_eq P A.emb.injective (A.patch y) z t (A.center y).symm
  rw [(all_zero t).mpr rfl, Fintype.card_fin] at e
  exact e.symm

def through (n : ℕ) : Set Y :=
  {y | ∀ h : y ∉ Set.range j, A.count ⟨y, h⟩ ≤ n}

theorem through_iff (n : ℕ) (z : Poly J false × F) :
    P.whole z ∈ A.through n ↔ depth z ≤ n := by
  constructor
  · intro h
    by_cases hz : P.whole z ∈ Set.range j
    · obtain ⟨t, rfl⟩ := P.precise z hz
      haveI : IsEmpty (Branch (tangentForget J t)) :=
        ⟨fun i => (t.1 i.val).property.2 rfl i.property⟩
      simp [depth]
    · exact (A.count_eq P z hz) ▸ h hz
  · intro e h
    rw [A.count_eq P z h]
    exact e

theorem through_open (n : ℕ) : IsOpen (A.through n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  by_cases h : y ∈ Set.range j
  · exact Filter.mem_of_superset (A.emb.isOpen_range.mem_nhds h)
      (fun _ hx hn => (hn hx).elim)
  let a : ↥((Set.range j)ᶜ) := ⟨y, h⟩
  letI : Nonempty (Fin (A.count a)) := Fin.pos_iff_nonempty.mp (A.pos a)
  have hP : y ∈ Set.range (A.patch a).whole := ⟨_, A.center a⟩
  apply Filter.mem_of_superset ((A.patch a).full.isOpen_range.mem_nhds hP)
  rintro _ ⟨z, rfl⟩
  apply (A.through_iff (A.patch a) n z).mpr
  exact (depth_le z).trans (by rw [Fintype.card_fin]; exact hy h)

def stage (n : ℕ) : Opens Y := ⟨A.through n, A.through_open n⟩

theorem stage_zero : (A.stage 0 : Set Y) = Set.range j := by
  ext y
  constructor
  · intro h
    by_contra hy
    exact (A.pos ⟨y, hy⟩).not_ge (h hy)
  · exact fun hy h => (h hy).elim

theorem stage_top : A.stage d = ⊤ := by
  apply top_unique
  exact fun y _ h => A.bound ⟨y, h⟩

theorem stage_mono {n m : ℕ} (h : n ≤ m) : A.stage n ≤ A.stage m :=
  fun _ hy e => (hy e).trans h

theorem stage_contains (n : ℕ) (x : X) : j x ∈ A.stage n :=
  fun h => (h ⟨x, rfl⟩).elim

theorem stage_preimage {n : ℕ} (h : Fintype.card J = n+1) :
    P.whole ⁻¹' (A.stage n : Set Y) = (SNC.center J F)ᶜ := by
  ext z
  change P.whole z ∈ A.through n ↔ z ∉ SNC.center J F
  rw [A.through_iff, ← all_zero, h]
  have e := depth_le z
  omega

def includeStage (n : ℕ) : C(↥(A.stage n), Y) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

theorem includeStage_open (n : ℕ) : IsOpenEmbedding (A.includeStage n) :=
  (A.stage n).isOpen.isOpenEmbedding_subtypeVal

def nextStage (n : ℕ) : C(↥(A.stage n), ↥(A.stage (n+1))) where
  toFun y := ⟨y.val, A.stage_mono (Nat.le_succ n) y.property⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

theorem nextStage_open (n : ℕ) : IsOpenEmbedding (A.nextStage n) :=
  IsOpenEmbedding.of_comp _ (A.includeStage_open (n+1)) (A.includeStage_open n)

theorem new_point (n : ℕ) (y : ↥(A.stage (n+1))) (h : y ∉ Set.range (A.nextStage n)) :
    ∃ hy : y.val ∉ Set.range j, A.count ⟨y.val, hy⟩ = n+1 := by
  have hn : y.val ∉ A.stage n := fun t => h ⟨⟨y.val, t⟩, rfl⟩
  have hy : y.val ∉ Set.range j := by
    rintro ⟨x, hx⟩
    exact hn (hx ▸ A.stage_contains n x)
  refine ⟨hy, le_antisymm (y.property hy) (Nat.succ_le_of_lt (lt_of_not_ge ?_))⟩
  exact fun e => hn (fun _ => e)

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
