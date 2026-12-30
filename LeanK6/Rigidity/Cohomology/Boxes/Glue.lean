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

public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.ShrinkingLemma

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Gluing Alexander–Spanier representatives

A closed shrinking on the open union controls which representatives can be
selected near each point, including points on the boundary of another patch.
-/

namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains

open Set Filter Topology

variable {X V : Type*} [MetricSpace X] {n : ℕ}

/-- The representatives agree on all tuples sufficiently close to each point of `s`. -/
def Match (s : Set X) (f g : (Fin (n + 1) → X) → V) : Prop :=
  ∀ x ∈ s, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    ∀ v : Fin (n + 1) → X, (∀ i, v i ∈ W) → f v = g v

/-- Near each covered point, the label takes only finitely many values, all
of which index open sets containing that point. Outside the union it is arbitrary. -/
private theorem exists_label {ι : Type*} [Nonempty ι] {U : ι → Set X}
    (o : ∀ i, IsOpen (U i)) :
    ∃ label : X → ι, ∀ x ∈ ⋃ i, U i, ∃ I : Set ι, I.Finite ∧
      (∀ j ∈ I, x ∈ U j) ∧ ∀ᶠ y in 𝓝 x, label y ∈ I := by
  let A : Set X := ⋃ i, U i
  have oA : IsOpen A := isOpen_iUnion o
  let u : ι → Set A := fun i => Subtype.val ⁻¹' U i
  have cover : ⋃ i, u i = univ :=
    iUnion_eq_univ_iff.mpr fun x =>
      show ∃ i, (x : X) ∈ U i from mem_iUnion.mp x.property
  obtain ⟨R, oR, coverR, lfR, subR⟩ :=
    precise_refinement u (fun i => (o i).preimage continuous_subtypeVal) cover
  obtain ⟨C, coverC, closedC, subC⟩ :=
    exists_iUnion_eq_closed_subset oR lfR.point_finite coverR
  have lfC : LocallyFinite C := lfR.subset subC
  choose k hk using iUnion_eq_univ_iff.mp coverC
  have inj : Function.Injective (Subtype.val : A → X) := Subtype.val_injective
  obtain ⟨label, hlabel⟩ := inj.surjective_comp_right k
  refine ⟨label, ?_⟩
  intro x hx
  let p : A := ⟨x, hx⟩
  refine ⟨{j | p ∈ C j}, lfC.point_finite p, fun j hj => subR j (subC j hj), ?_⟩
  change ∀ᶠ y in 𝓝 (p : X), label y ∈ {j | p ∈ C j}
  rw [← oA.isOpenEmbedding_subtypeVal.map_nhds_eq p, eventually_map]
  filter_upwards [lfC.eventually_subset closedC p] with y hy
  rw [show label y = k y from congrFun hlabel y]
  exact hy (hk y)

/-- Glue a compatible family over any open union. A nonempty index type lets
us choose a representative even on tuples outside the union, with no structure on `V`. -/
theorem patch_family {ι : Type*} [Nonempty ι] {U : ι → Set X}
    {F : ι → (Fin (n + 1) → X) → V} (o : ∀ i, IsOpen (U i))
    (e : ∀ i j, Match (U i ∩ U j) (F i) (F j)) :
    ∃ h, ∀ i, Match (U i) h (F i) := by
  obtain ⟨label, hlabel⟩ := exists_label o
  refine ⟨fun v => F (label (v 0)) v, ?_⟩
  intro i x hx
  obtain ⟨I, hI, hU, hN⟩ := hlabel x (mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨N, subN, oN, hxN⟩ := mem_nhds_iff.mp hN
  haveI : Finite I := hI.to_subtype
  choose W oW hxW eqW using fun j : I => e j i x ⟨hU j j.property, hx⟩
  refine ⟨N ∩ ⋂ j : I, W j, oN.inter (isOpen_iInter_of_finite oW),
    ⟨hxN, mem_iInter.mpr hxW⟩, ?_⟩
  intro v hv
  let j : I := ⟨label (v 0), subN (hv 0).1⟩
  exact eqW j v fun a => mem_iInter.mp (hv a).2 j

/-- Two representatives agreeing locally on the overlap glue up to local agreement. -/
theorem patch {s t : Set X} {f g : (Fin (n + 1) → X) → V}
    (os : IsOpen s) (ot : IsOpen t) (e : Match (s ∩ t) f g) :
    ∃ h, Match s h f ∧ Match t h g := by
  let U : Bool → Set X := fun b => cond b s t
  let F : Bool → (Fin (n + 1) → X) → V := fun b => cond b f g
  have o : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact ot
    · exact os
  have agree : ∀ i j, Match (U i ∩ U j) (F i) (F j) := by
    rintro (_ | _) (_ | _) x hx
    · exact ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩
    · obtain ⟨W, oW, hxW, eqW⟩ := e x ⟨hx.2, hx.1⟩
      exact ⟨W, oW, hxW, fun v hv => (eqW v hv).symm⟩
    · exact e x hx
    · exact ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ := patch_family o agree
  exact ⟨h, hh true, hh false⟩

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
