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

public import LeanK6.ColoredSpheres.RibbonOperators.Relations

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Minimal supports and their coordinate isomorphisms -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U V : Submodule k A}
variable {I : Type*} [Fintype I] {x : I → A} {s : Finset I}

def Minimal (ρ : J →ₐ[k] Module.End k A) (x : I → A) (s : Finset I) : Prop :=
  relations ρ x s ≠ ⊥ ∧ ∀ i ∈ s, ∀ b ∈ relations ρ x s, b i = 0 → b = 0

theorem minimal (h : relations ρ x Finset.univ ≠ ⊥) : ∃ s, Minimal ρ x s := by
  classical
  let F := Finset.univ.filter (fun s => relations ρ x s ≠ ⊥)
  have hF : F.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image F Finset.card hF
  refine ⟨s,(Finset.mem_filter.mp hs).2,?_⟩
  intro i hi b hb h₀
  by_contra hne
  apply (not_le_of_gt (Finset.card_erase_lt_of_mem hi))
  apply hmin
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Submodule.ne_bot_iff _ |>.mpr
    ⟨b,⟨?_,hb.2⟩,hne⟩⟩
  intro j hj
  by_cases hji : j = i
  · rwa [hji]
  exact hb.1 j fun hjs => hj (Finset.mem_erase.mpr ⟨hji,hjs⟩)

theorem Minimal.unique (h : Minimal ρ x s) {i : I} (hi : i ∈ s)
    {b c : I → A} (hb : b ∈ relations ρ x s) (hc : c ∈ relations ρ x s)
    (e : b i = c i) : b = c :=
  sub_eq_zero.mp (h.2 i hi _ ((relations ρ x s).sub_mem hb hc) (sub_eq_zero.mpr e))

theorem Minimal.nonzero (h : Minimal ρ x s) {i : I} (hi : i ∈ s) :
    image ρ x s i ≠ ⊥ := by
  obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  exact (Submodule.ne_bot_iff _).mpr ⟨b i,⟨b,hb,rfl⟩,fun hz => hb' (h.2 i hi b hb hz)⟩

theorem Minimal.section_exists (h : Minimal ρ x s) {i : I} (hi : i ∈ s) :
    ∃ r : A →ₗ[k] (I → A), (∀ a, r a ∈ relations ρ x s) ∧
      ∀ b ∈ relations ρ x s, r (b i) = b := by
  let f : relations ρ x s →ₗ[k] A := (LinearMap.proj i).comp (relations ρ x s).subtype
  have hf : Function.Injective f := fun b c e =>
    Subtype.ext (h.unique hi b.property c.property e)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨(relations ρ x s).subtype.comp g, fun a => (g a).property,?_⟩
  intro b hb
  have h' := LinearMap.congr_fun hg (⟨b,hb⟩ : relations ρ x s)
  exact congrArg Subtype.val h'

end Tails
end LeanK6.ColoredSpheres.Braid

