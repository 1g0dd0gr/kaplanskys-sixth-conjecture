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

public import LeanK6.TensorNorms.ValuedFields.UltraIntegral

/-! # An increasing finite exhaustion of the operations in §5.4 -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust
open Filter LeanK6.Ultra

variable {E A : Type} (R : Set (E → Prop))

/-- A property obtained by imposing countably many individual operations.
There is no restriction on the number of coordinates tested by one
operation inside a finite subsystem. -/
def ByStages (P : (ℕ → E) → Prop) : Prop :=
  ∃ S : Set (E → Prop), S.Countable ∧ S ⊆ R ∧
    ∀ g : ℕ → E, (∀ r ∈ S, ∀ᶠ n in atTop, r (g n)) → P g

variable {R} {P Q : (ℕ → E) → Prop}

theorem ByStages.operation (r : E → Prop) (hr : r ∈ R) :
    ByStages R fun g => ∀ᶠ n in atTop, r (g n) :=
  ⟨{r},Set.countable_singleton _,Set.singleton_subset_iff.mpr hr,
    fun _ h => h r rfl⟩

theorem ByStages.imp (h : ByStages R P) (hp : ∀ g, P g → Q g) : ByStages R Q := by
  obtain ⟨S,hs,he,hw⟩ := h
  exact ⟨S,hs,he,fun g hg => hp g (hw g hg)⟩

theorem ByStages.both (hp : ByStages R P) (hq : ByStages R Q) :
    ByStages R fun g => P g ∧ Q g := by
  obtain ⟨S,hs,he,hw⟩ := hp
  obtain ⟨T,ht,hu,hv⟩ := hq
  exact ⟨S ∪ T,hs.union ht,Set.union_subset he hu,fun g h =>
    ⟨hw g (fun r hr => h r (.inl hr)),hv g (fun r hr => h r (.inr hr))⟩⟩

theorem ByStages.all [Countable A] {U : (ℕ → E) → A → Prop}
    (h : ∀ i, ByStages R (fun g => U g i)) : ByStages R fun g => ∀ i, U g i := by
  unfold ByStages at h
  choose S hs he ht using h
  refine ⟨⋃ i, S i,Set.countable_iUnion hs,Set.iUnion_subset he,fun g hg i => ?_⟩
  exact ht i g fun r hr => hg r (Set.mem_iUnion.mpr ⟨i,hr⟩)

theorem ByStages.obtain_sequence (hp : ByStages R P)
    (h : ∀ (T : Type) [Fintype T] (r : T → E → Prop),
      (∀ i, r i ∈ R) → ∃ g, ∀ i, r i g) : ∃ g, P g := by
  obtain ⟨S,hS,he,hu⟩ := hp
  haveI : Countable S := hS.to_subtype
  obtain ⟨B,_,hB⟩ := exhaustion S
  choose g hg using fun n => h (B n) (fun i => i.val.val) (fun i => he i.val.property)
  refine ⟨g,hu g fun r hr => ?_⟩
  filter_upwards [hB ⟨r,hr⟩] with n hn
  exact hg n ⟨⟨r,hr⟩,hn⟩

end LeanK6.Exhaust
