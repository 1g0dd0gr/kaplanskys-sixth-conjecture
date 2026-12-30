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

public import LeanK6.Rigidity.BoundaryStrata.Blocks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Strata
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold
open scoped Classical

variable {m r : ℕ} [NeZero r]
variable {n : ℕ} {C : Tree n} {V : C.Vertex} {β : ℕ → ℕ}

abbrev Down {n : ℕ} {C : Tree n} (V : C.Vertex) := {i : Fin n // Tree.Canonical V i}

def attached {n : ℕ} {C : Tree n} (V : C.Vertex) : Option (Down V) → Fin (n+1) → Prop
  | none,k => ¬ ∃ l : Fin n, l.val = k.val ∧ l ∈ V.val
  | some i,k => ∃ l : Fin n, l.val = k.val ∧ l ∈ Tree.branch V i.val

def port (e : Fin m ≃ Down V) (j : Fin (m+1)) : Option (Down V) :=
  if h : j.val < m then some (e ⟨j.val,h⟩) else none

def splits (β : ℕ → ℕ) (m : ℕ) {n : ℕ} {C : Tree n} (V : C.Vertex) :=
  ∃ e : Fin m ≃ Down V, ∀ (j : Fin (m+1)) (k : Fin (n+1)),
    attached V (port e j) k ↔ β j.val ≤ k.val ∧ k.val < β (j.val+1)

theorem locate (hz : β 0 = 0) {k : ℕ} (hk : k < β m) :
    ∃ j : Fin m, β j.val ≤ k ∧ k < β (j.val+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : k < β m
    · obtain ⟨j,hj⟩ := ih h
      exact ⟨j.castSucc,hj⟩
    exact ⟨Fin.last m,le_of_not_gt h,hk⟩

theorem Blocks.canonical (q : Blocks β m C V) (j : Fin m) :
    ∃ i : Down V, i.val.val = β j.val ∧
      ∀ k : Fin n, k ∈ Tree.branch V i.val ↔ β j.val ≤ k.val ∧ k.val < β (j.val+1) := by
  obtain ⟨i,e,h,f⟩ := q.labels j.val j.isLt
  have c : Tree.Canonical V i := by
    refine ⟨h,fun k hk t => ?_⟩
    rw [Fin.le_def,e]
    exact ((f k).mp (Finset.mem_filter.mpr ⟨hk,t⟩)).1
  exact ⟨⟨i,c⟩,e,f⟩

theorem Blocks.indexing (q : Blocks β m C V) (h : Cuts β m n) (hz : β 0 = 0) :
    ∃ e : Fin m ≃ Down V, ∀ (j : Fin m) (k : Fin n),
      k ∈ Tree.branch V (e j).val ↔ β j.val ≤ k.val ∧ k.val < β (j.val+1) := by
  choose g e b using q.canonical
  have inj : Function.Injective g := by
    intro i j t
    have k : β i.val = β j.val := by rw [← e,← e,t]
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact False.elim ((h.mono _ _ a j.isLt.le).ne k)
    · exact a
    exact False.elim ((h.mono _ _ a i.isLt.le).ne k.symm)
  have sur : Function.Surjective g := by
    intro i
    obtain ⟨j,t⟩ := locate hz ((q.span _).mp i.property.1)
    have z := (b j i.val).mpr t
    exact ⟨j,Subtype.ext ((g j).property.unique i.property (Finset.mem_filter.mp z).2.symm)⟩
  exact ⟨Equiv.ofBijective _ ⟨inj,sur⟩,b⟩

theorem Blocks.splits (q : Blocks β m C V) (h : Cuts β m n) (hz : β 0 = 0)
    (last : β (m+1) = n+1) : Strata.splits β m V := by
  obtain ⟨e,d⟩ := q.indexing h hz
  refine ⟨e,fun j k => ?_⟩
  unfold port
  split
  · rename_i hj
    let i : Fin m := ⟨j.val,hj⟩
    change (∃ l : Fin n, l.val = k.val ∧ l ∈ Tree.branch V (e i).val) ↔ _
    constructor
    · rintro ⟨l,hl,p⟩
      rw [← hl]
      exact (d _ _).mp p
    intro p
    have u := (h.le (show j.val+1 ≤ m from hj) le_rfl).trans h.last
    exact ⟨⟨k.val,p.2.trans_le u⟩,rfl,(d _ _).mpr p⟩
  rename_i hj
  have je : j.val = m := by omega
  rw [je,last,attached]
  constructor
  · intro e
    refine ⟨le_of_not_gt (fun a => e ⟨⟨k.val,a.trans_le h.last⟩,rfl,(q.span _).mpr a⟩),k.isLt⟩
  rintro ⟨lo,_⟩ ⟨l,e,b⟩
  have := (q.span l).mp b
  omega

theorem splits.valence (s : Strata.splits β m V) : Strata.valence V = m+1 := by
  obtain ⟨e,_⟩ := s
  change Fintype.card (Down V) + 1 = _
  rw [← Fintype.card_congr e,Fintype.card_fin]

end LeanK6.Divisibility.RootForms.Strata
end
