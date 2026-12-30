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

public import LeanK6.Moduli.MarkedSpheres.Relabel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory
open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.PeriodMaps.Canonical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Partitions

variable {n : ℕ}

def cut (e : m+1 = n) (d : Partition n) : Cut m :=
  ⟨strands e d,fun h => by
    have k := strands_lt e d
    rw [h,card_univ,Fintype.card_fin] at k
    omega,strands_two e d⟩

def gluePartition (S : Cut m) : Partition (m+1) :=
  ⟨(S.val.map (Fin.succEmb m))ᶜ,by
    have h := S.property.2
    have a : S.val.card < m := by
      simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (subset_univ _) S.property.1)
    rw [card_compl,card_map,Fintype.card_fin]
    refine ⟨by omega,by omega,fun x hx => ?_⟩
    rw [mem_compl,Finset.mem_map]
    rintro ⟨y,_,rfl⟩
    change y.val + 1 = 0 at hx
    omega⟩

theorem cut_glue (S : Cut m) : cut rfl (gluePartition S) = S := by
  apply Subtype.ext
  ext i
  change i ∈ strands rfl (gluePartition S) ↔ i ∈ S.val
  rw [mem_strands]
  change i.succ ∉ (S.val.map (Fin.succEmb m))ᶜ ↔ _
  simp

theorem glue_cut (d : Partition (m+1)) : gluePartition (cut rfl d) = d := by
  apply Subtype.ext
  ext x
  change x ∈ ((strands rfl d).map (Fin.succEmb m))ᶜ ↔ x ∈ d.val
  rcases Fin.eq_zero_or_eq_succ x with rfl|⟨i,rfl⟩
  · simp [d.property.2.2 0 rfl]
  have h : i ∈ strands rfl d ↔ i.succ ∉ d.val := mem_strands _ _ _
  simp [h]

def equivalence (e : m+1 = n) : Partition n ≃ Cut m := by
  subst n
  exact ⟨cut rfl,gluePartition,glue_cut,cut_glue⟩

theorem equivalence_cut (e : m+1 = n) (d : Partition n) :
    equivalence e d = cut e d := by subst n; rfl

open Grafted

theorem reindex (e : m+1 = n) (d : Partition n) :
    (seam (boundaryJoin e d)).map (positions m (position e d).braid).toEmbedding = strands e d := by
  ext k
  let P := position e d
  rw [Finset.mem_map,P.marks]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := mem_run.mp ((mem_seam _).mp hx)
    exact ⟨x.val,h.1,h.2,place_positions P.braid x⟩
  rintro ⟨x,b,c,h⟩
  let i : Fin m := ⟨x,lt_of_lt_of_le c P.le⟩
  refine ⟨i,(mem_seam _).mpr (mem_run.mpr ⟨b,c⟩),Fin.ext ?_⟩
  exact (place_positions P.braid i).symm.trans h

end Partitions

end LeanK6.Divisibility.Moduli
end
