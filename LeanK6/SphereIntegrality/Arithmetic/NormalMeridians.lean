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

public import LeanK6.ColoredSpheres.RelativeHomology.Meridians
public import Mathlib.GroupTheory.Schreier

@[expose] public section

/-!
# Choosing conjugates of the meridian tests

The normal closure has finite index. Schreier's lemma and finite word support then
give a finite family of conjugates generating this subgroup. The exponent bound passes
to that family and triviality of restrictions there implies triviality on the original
meridians.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Crossing
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxHeartbeats 130000

variable {G : Type*} [Group G]

private theorem finite_support {s : Set G} {g : G} (hg : g ∈ Subgroup.closure s) :
    ∃ S : Set G, S.Finite ∧ S ⊆ s ∧ g ∈ Subgroup.closure S := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨{x},Set.finite_singleton _,Set.singleton_subset_iff.mpr hx,
      Subgroup.subset_closure (Set.mem_singleton _)⟩
  | one => exact ⟨∅,Set.finite_empty,Set.empty_subset _,Subgroup.one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨X,finX,sx,xX⟩ := hx
    obtain ⟨Y,finY,sy,yY⟩ := hy
    exact ⟨X ∪ Y,finX.union finY,Set.union_subset sx sy,Subgroup.mul_mem _
      (Subgroup.closure_mono Set.subset_union_left xX)
      (Subgroup.closure_mono Set.subset_union_right yY)⟩
  | inv x _ hx =>
    obtain ⟨X,finX,sx,xX⟩ := hx
    exact ⟨X,finX,sx,Subgroup.inv_mem _ xX⟩

theorem meridian_generators [Group.FG G] (s : Set G) (fin : s.Finite)
    [Finite (G ⧸ Subgroup.normalClosure s)] :
    ∃ S : Set G, S.Finite ∧ s ⊆ S ∧ S ⊆ Group.conjugatesOfSet s ∧
      Subgroup.closure S = Subgroup.normalClosure s := by
  let H := Subgroup.normalClosure s
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr inferInstance
  have fg : H.FG := (Group.fg_iff_subgroup_fg H).mp inferInstance
  obtain ⟨B,gen,fB⟩ := (Subgroup.fg_iff H).mp fg
  have aux (b : B) : ∃ T : Set G, T.Finite ∧ T ⊆ Group.conjugatesOfSet s ∧
      b.val ∈ Subgroup.closure T := by
    apply finite_support
    change b.val ∈ H
    rw [← gen]
    exact Subgroup.subset_closure b.property
  choose T fT sT mT using aux
  let S := s ∪ ⋃ b : B, T b
  have inc : S ⊆ Group.conjugatesOfSet s :=
    Set.union_subset Group.subset_conjugatesOfSet (Set.iUnion_subset sT)
  letI : Finite B := fB
  refine ⟨S,fin.union (Set.finite_iUnion fT),Set.subset_union_left,inc,?_⟩
  refine le_antisymm (Subgroup.closure_mono inc) ?_
  change H ≤ Subgroup.closure S
  rw [← gen,Subgroup.closure_le]
  intro b hb
  exact Subgroup.closure_mono
    (Set.Subset.trans (Set.subset_iUnion T (⟨b,hb⟩ : B)) Set.subset_union_right) (mT ⟨b,hb⟩)

theorem conjugate_powers {M : Type*} [Monoid M] (ρ : G →* M)
    {r : ℕ} {s : Set G} (test : ∀ t ∈ s, ρ (t^r) = 1)
    (g : G) (hg : g ∈ Group.conjugatesOfSet s) : ρ (g^r) = 1 := by
  obtain ⟨t,ht,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨u,rfl⟩ := isConj_iff.mp hc
  change ρ (MulAut.conj u t ^ r) = 1
  rw [← map_pow,MulAut.conj_apply,map_mul,map_mul,test _ ht,mul_one,←map_mul,mul_inv_cancel,map_one]

theorem test_restrictions {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s S : Set G} (sub : s ⊆ S) (P : Period K G V)
    (h : Cochain.cls P ∈ Cochain.localKernel P.T
      (axes (fun _ : S => 1) (meridian S))) :
    Cochain.cls P ∈ Cochain.localKernel P.T (axes (fun _ : s => 1) (meridian s)) := by
  apply (Cochain.in_localKernel P _).mpr
  rintro ⟨⟨t,ht⟩,i⟩
  exact (Cochain.in_localKernel P _).mp h ⟨⟨t,sub ht⟩,i⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
