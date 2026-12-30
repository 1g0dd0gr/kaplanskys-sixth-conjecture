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

public import LeanK6.Moduli.Stacks.LocalCharts.Descent
public import LeanK6.SphereIntegrality.Arithmetic.NormalSubgroupRestriction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}


open LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.NormalSubgroupRestriction Module

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Group G] (ρ : G →* End ℂ V)

omit [FiniteDimensional ℂ V] in
theorem core_stable (B : Submodule ℂ V) : Stable ρ (⨅ g : G, B.comap (ρ g)) := by
  intro g x hx
  apply (Submodule.mem_iInf _).mpr
  intro h
  change ρ h (ρ g x) ∈ B
  rw [← mul_apply_eq_comp,← map_mul]
  exact (Submodule.mem_iInf _).mp hx (h*g)

theorem complement_piece (ss : Semisimple ρ) (B : Submodule ℂ V) (n : B ≠ ⊤)
    (H : Subgroup G) :
    ∃ M : Submodule ℂ V, Stable (ρ.comp H.subtype) M ∧
      (∀ T, T ≤ M → Stable (ρ.comp H.subtype) T → T ≠ ⊥ → M ≤ T) ∧
      ∃ g, ¬ M.map (ρ g) ≤ B := by
  let C := ⨅ g : G, B.comap (ρ g)
  have le : C ≤ B := by
    intro x h
    have e : ρ 1 x ∈ B := (Submodule.mem_iInf _).mp h 1
    simpa using e
  obtain ⟨D,hD,sD⟩ := ss C (core_stable ρ B)
  have nd : D ≠ ⊥ := by
    intro k
    exact n (top_unique ((show ⊤ ≤ C by simpa [k] using hD.sup_eq_top.ge).trans le))
  have ex : ∃ M : Submodule ℂ V, M ≤ D ∧ Stable (ρ.comp H.subtype) M ∧ M ≠ ⊥ :=
    ⟨D,le_rfl,fun g => sD g,nd⟩
  obtain ⟨M,⟨m,h,nm⟩,mx⟩ := (extrema _ ex).1
  refine ⟨M,h,fun T l t k => le_of_eq ?_,?_⟩
  · exact (Submodule.eq_of_le_of_finrank_le l (mx T ⟨l.trans m,t,k⟩)).symm
  by_contra! e
  have i : M ≤ C := fun x h => (Submodule.mem_iInf _).mpr fun g => e g ⟨x,h,rfl⟩
  exact nm (le_bot_iff.mp (hD.disjoint i m))

theorem normal_split (ss : Semisimple ρ) (H : Subgroup G) [H.Normal] :
    Semisimple (ρ.comp H.subtype) := by
  intro W hw
  let τ := ρ.comp H.subtype
  have ex : ∃ U : Submodule ℂ V, Stable τ U ∧ Disjoint W U :=
    ⟨⊥,by intro g x hx; rw [Submodule.mem_bot] at hx; rw [hx,map_zero]; exact Submodule.zero_mem _,
      disjoint_bot_right⟩
  obtain ⟨U,⟨hu,d⟩,mx⟩ := (extrema _ ex).2
  refine ⟨U,⟨d,codisjoint_iff.mpr ?_⟩,hu⟩
  by_contra ne
  let B := W ⊔ U
  obtain ⟨M,hM,h, g,ng⟩ := complement_piece ρ ss B ne H
  have k : Disjoint B (M.map (ρ g)) := by
    let T := M ⊓ B.comap (ρ g)
    have b := translate_back ρ H B g (sup_stable τ _ _ hw hu)
    have t : Stable τ T := fun i x l => ⟨hM i x l.1,b i x l.2⟩
    have e : T = ⊥ := by
      by_contra z
      exact ng (Submodule.map_le_iff_le_comap.mpr ((h T inf_le_left t z).trans inf_le_right))
    apply Submodule.disjoint_def.mpr
    rintro _ a ⟨x,l,rfl⟩
    have m : x ∈ T := ⟨l,a⟩
    rw [e,Submodule.mem_bot] at m
    rw [m,map_zero]
  have t := sup_stable τ _ _ hu (translate ρ H M g hM)
  have c : U ⊔ M.map (ρ g) = U := (Submodule.eq_of_le_of_finrank_le le_sup_left
    (mx _ ⟨t,disjoint_sup W U _ d k⟩)).symm
  exact ng ((sup_le_iff.mp c.le).2.trans le_sup_right)


theorem subgroup_split (ss : Semisimple ρ) (H : Subgroup G) [H.FiniteIndex] :
    Semisimple (ρ.comp H.subtype) := by
  let N := H.normalCore.subgroupOf H
  let p := Constituent.ordinary (ρ.comp H.subtype)
  have h := normal_split ρ ss H.normalCore
  apply Period.split_of_finite_index p N
  intro W hW
  obtain ⟨U,k,s⟩ := h W (fun i => hW ⟨⟨i.val,H.normalCore_le i.property⟩,i.property⟩)
  exact ⟨U,k,fun i => s ⟨i.val.val,i.property⟩⟩

variable {S : Type*} [Group S] (f : S →* G) [f.range.FiniteIndex]

theorem finite_restrict (ss : Semisimple ρ) : Semisimple (ρ.comp f) :=
  (subgroup_split ρ ss f.range).onto f.rangeRestrict_surjective

omit [FiniteDimensional ℂ V] in
theorem finite_detect (ss : Semisimple (ρ.comp f)) : Semisimple ρ := by
  apply Period.split_of_finite_index (Constituent.ordinary ρ) f.range
  intro W hW
  obtain ⟨U,d,h⟩ := ss W (fun i => hW (f.rangeRestrict i))
  refine ⟨U,d,fun i => ?_⟩
  obtain ⟨i,rfl⟩ := f.rangeRestrict_surjective i
  exact h i

end LeanK6.Divisibility.FiniteDescent
end

