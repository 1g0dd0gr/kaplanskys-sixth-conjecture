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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoDeck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Local product charts for the orbit map of a finite free action. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Deck
variable {Y X G : Type*} [TopologicalSpace Y] [TopologicalSpace X] [Group G]
  {q : Y → X} (A : Deck q G)

variable {U : Set Y}

def spread (U : Set Y) : U × G → q ⁻¹' (q '' U) :=
  fun z => ⟨A.move z.2 z.1.val, z.1.val, z.1.property, (A.move_eq _ _).symm⟩

theorem spread_bij (h : A.Slice U) : Function.Bijective (A.spread U) := by
  constructor
  · rintro ⟨x,g⟩ ⟨y,k⟩ eq
    have e : A.move g x = A.move k y := congrArg Subtype.val eq
    have he : x = y := Subtype.ext (A.injective h x.property y.property (by
      rw [← A.move_eq g x,← A.move_eq k y,e]))
    subst y
    rw [A.cancel e]
  · rintro ⟨y,x,hx,eq⟩
    obtain ⟨g,hg⟩ := (A.orbit x y).mp eq
    exact ⟨(⟨x,hx⟩,g),Subtype.ext hg⟩

theorem spread_open [TopologicalSpace G] (ho : IsOpen U) : IsOpenMap (A.spread U) := by
  let f : U × G → Y := fun z => A.move z.2 z.1
  have hf : IsOpenMap f := by
    intro S hS
    rw [show f '' S = ⋃ g : G,
      (fun x : U => A.move g x) '' ((fun x : U => (x,g)) ⁻¹' S) from by
        ext y
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨⟨x,g⟩,h,rfl⟩
          exact ⟨g,x,h,rfl⟩
        · rintro ⟨g,x,h,rfl⟩
          exact ⟨(x,g),h,rfl⟩]
    apply isOpen_iUnion
    intro g
    exact ((A.move g).isOpenMap.comp ho.isOpenMap_subtype_val) _
      (hS.preimage (continuous_id.prodMk continuous_const))
  exact hf.codRestrict _

theorem spread_homeo [TopologicalSpace G] [DiscreteTopology G] (h : A.Slice U)
    (ho : IsOpen U) :
    ∃ H : q ⁻¹' (q '' U) ≃ₜ (q '' U) × G, ∀ x, (H x).1.val = q x.val := by
  have hc : Continuous (A.spread U) := by
    apply continuous_prod_of_discrete_right.mpr
    intro g
    exact ((A.move g).continuous.comp continuous_subtype_val).subtype_mk _
  let F := Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective _ (A.spread_bij h))
    hc (A.spread_open ho)
  obtain ⟨b,hb⟩ := A.sheet h ho
  refine ⟨F.symm.trans (b.prodCongr (Homeomorph.refl G)),?_⟩
  intro x
  obtain ⟨⟨y,g⟩,rfl⟩ := F.surjective x
  rw [Homeomorph.trans_apply,F.symm_apply_apply]
  exact (hb y).trans (A.move_eq _ _).symm

include A in
theorem covering [T2Space Y] [Finite G] : IsCoveringMap q := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  intro x
  obtain ⟨y,rfl⟩ := A.onto x
  obtain ⟨U,ho,hy,h⟩ := A.slice_neighborhood y
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I:=G)
    ⟨inferInstance,q '' U,⟨y,hy,rfl⟩,A.op U ho,(A.op U ho).preimage A.cont,A.spread_homeo h ho⟩

end Deck
end LeanK6.PeriodMaps.Sphere.Geo
