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

public import LeanK6.Rigidity.Cohomology.Extension.MiddleExtension

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# §4.6, line 824. Alexander–Spanier exactness under open embeddings

Transport local equality on tuples in both directions. Extending a representative
along the map on tuples needs no point of the source, even at arity zero.
-/

namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains

variable {X Y V : Type*}

/-- Extend by zero off the image of the tuple map. This also works for empty X. -/
private theorem extend_terms [Zero V] {f : X → Y} (hf : Function.Injective f) {m : ℕ}
    (a : Terms X V m) : ∃ b : Terms Y V m, pull f b = a := by
  let F : (Fin m → X) → (Fin m → Y) := fun t => f ∘ t
  have hF : Function.Injective F := hf.comp_left
  exact ⟨Function.extend F a 0, funext (hF.extend_apply a 0)⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Local agreement on the image can be tested after pulling both terms back. -/
private theorem equivalent_image_iff_pull {s : Set X} (o : IsOpen s) (f : X → Y)
    (hf : Topology.IsOpenEmbedding f) {m : ℕ} {a b : Terms Y V m} :
    Equivalent (f '' s) a b ↔ Equivalent s (pull f a) (pull f b) := by
  constructor
  · intro h x hx
    obtain ⟨W, oW, hfx, agree⟩ := h (f x) ⟨x, hx, rfl⟩
    exact ⟨f ⁻¹' W, oW.preimage hf.continuous, hfx, fun t ht => agree (f ∘ t) ht⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨W, oW, hxW, agree⟩ := h x hx
    refine ⟨f '' (W ∩ s), hf.isOpenMap _ (oW.inter o), ⟨x, ⟨hxW, hx⟩, rfl⟩, ?_⟩
    intro t ht
    choose u hu he using ht
    have e : f ∘ u = t := funext he
    rw [← e]
    exact agree u fun i => (hu i).1

variable [AddCommGroup V]

/-- An open embedding preserves and reflects exactness at arity n + 1. -/
theorem sound_iff_at_embedding {s : Set X} (o : IsOpen s) (f : X → Y)
    (hf : Topology.IsOpenEmbedding f) {n : ℕ} :
    Sound V s n ↔ Sound V (f '' s) n := by
  constructor
  · intro h a ha
    rw [equivalent_image_iff_pull o f hf, pull_delta] at ha
    obtain ⟨b, hb⟩ := h (pull f a) ha
    -- Extend a primitive and test its coboundary after pulling back.
    obtain ⟨B, hB⟩ := extend_terms hf.injective b
    refine ⟨B, ?_⟩
    rw [equivalent_image_iff_pull o f hf, pull_delta, hB]
    exact hb
  · intro h a ha
    -- An extension of the cocycle is closed locally on the image.
    obtain ⟨A, hA⟩ := extend_terms hf.injective a
    have closed : Equivalent (f '' s) (delta A) 0 := by
      rw [equivalent_image_iff_pull o f hf, pull_delta, hA]
      exact ha
    obtain ⟨b, hb⟩ := h A closed
    rw [equivalent_image_iff_pull o f hf, pull_delta, hA] at hb
    exact ⟨pull f b, hb⟩

/-- Pull exactness on the image back to the open set in the source. -/
theorem sound_at_embedding {s : Set X} (o : IsOpen s) (f : X → Y)
    (hf : Topology.IsOpenEmbedding f) {n : ℕ} (h : Sound V (f '' s) n) :
    Sound V s n :=
  (sound_iff_at_embedding o f hf).mpr h

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
