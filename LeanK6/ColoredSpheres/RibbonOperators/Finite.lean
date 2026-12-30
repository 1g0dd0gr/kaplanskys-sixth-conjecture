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

public import LeanK6.ColoredSpheres.RibbonOperators.Rows

@[expose] public section

/-! # The pure subgroup has finite index and finite generators -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids

variable {G : Type*} [Group G] (m : ℕ)

def squares : Set (Disk m) := Set.range (fun i => gen m i ^ 2)
def twoTurns : Set (Disk m) := Group.conjugatesOfSet (squares m)
def ordered : Subgroup (Disk m) := Subgroup.normalClosure (squares m)
instance orderedNormal {m : ℕ} : (ordered m).Normal := by unfold ordered; infer_instance

theorem gen_sq {m : ℕ} (i : ℕ) : gen m i ^ 2 ∈ ordered m :=
  Subgroup.subset_normalClosure (show gen m i ^ 2 ∈ squares m from ⟨i,rfl⟩)

theorem closure_gen : Subgroup.closure (Set.range (gen m)) = ⊤ :=
  PresentedGroup.closure_range_of _

theorem disk_induction {P : Disk m → Prop}
    (one : P 1) (atom : ∀ i, P (gen m i))
    (inv : ∀ g, P g → P g⁻¹) (mul : ∀ g h, P g → P h → P (g*h))
    (g : Disk m) : P g := by
  have h : g ∈ Subgroup.closure (Set.range (gen m)) := by rw [closure_gen]; trivial
  induction h using Subgroup.closure_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha; exact atom i
  | one => exact one
  | mul a b _ _ ih ig => exact mul a b ih ig
  | inv a _ ih => exact inv a ih

instance diskFG (m : ℕ) : Group.FG (Disk m) := by
  refine Group.fg_iff.mpr ⟨Set.range (gen m),closure_gen m,?_⟩
  apply (((Set.finite_Iic m).image (gen m)).insert 1).subset
  rintro _ ⟨i,rfl⟩
  by_cases h : i ≤ m
  · exact Or.inr ⟨i,h,rfl⟩
  · exact Or.inl ((relations m).small i (by omega))

theorem quotient_finite : Finite (Disk m ⧸ ordered m) := by
  let f := QuotientGroup.mk' (ordered m)
  let b := fun i => f (gen m i)
  have h : Relations m b := by
    constructor
    · intro i hi; dsimp [b]; rw [(relations m).small _ hi,map_one]
    · intro i j he
      simpa only [map_mul] using congrArg f ((relations m).far i j he)
    · intro i he
      simpa only [map_mul] using congrArg f ((relations m).three i he)
  have hs (i) : b i * b i = 1 := by
    rw [← pow_two]
    change f (gen m i) ^ 2 = _
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (gen_sq i)
  have hg : Subgroup.closure (Set.range b) = ⊤ := by
    have ha := congrArg (Subgroup.map f) (closure_gen m)
    rw [MonoidHom.map_closure,← Set.range_comp,← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)] at ha
    exact ha
  have hfin := finite_span h hs
  rw [hg,Subgroup.coe_top] at hfin
  exact Set.finite_univ_iff.mp hfin

instance orderedIndex (m : ℕ) : (ordered m).FiniteIndex :=
  Subgroup.finiteIndex_iff_finite_quotient.mpr (quotient_finite m)

abbrev pure {m : ℕ} (H : Subgroup (Disk m)) : Subgroup H := (ordered m).subgroupOf H

theorem pureIndex {m : ℕ} (H : Subgroup (Disk m)) : (pure H).FiniteIndex := inferInstance

theorem pureFG {m : ℕ} (H : Subgroup (Disk m)) (h : ordered m ≤ H) : (pure H).FG := by
  letI : H.FiniteIndex := Subgroup.finiteIndex_of_le h
  exact (Group.fg_iff_subgroup_fg _).mp inferInstance
end LeanK6.ColoredSpheres.Braid.DiskBraids

