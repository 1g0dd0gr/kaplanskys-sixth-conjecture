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

public import LeanK6.Moduli.Stacks.Orbifolds.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

def Near (f : Y → Z) (y : Y) : Prop := ∃ s ∈ 𝓝 y, ContinuousOn f s

namespace Near
variable {f : Y → Z} {g : Z → W} {y : Y}

theorem of_continuous (h : Continuous f) : Near f y :=
  ⟨univ,Filter.univ_mem,h.continuousOn⟩

theorem at_point (h : Near f y) : ContinuousAt f y := by
  obtain ⟨s,hs,hf⟩ := h
  exact hf.continuousAt hs

theorem comp (h : Near g (f y)) (k : Near f y) : Near (fun z => g (f z)) y := by
  obtain ⟨t,ht,hg⟩ := h
  obtain ⟨s,hs,hf⟩ := k
  exact ⟨s ∩ f ⁻¹' t,inter_mem hs ((hf.continuousAt hs) ht),
    hg.comp (hf.mono inter_subset_left) inter_subset_right⟩

theorem congr (h : Near f y) {g : Y → Z} (e : f =ᶠ[𝓝 y] g) : Near g y := by
  obtain ⟨s,hs,hf⟩ := h
  exact ⟨s ∩ {x | f x = g x},inter_mem hs e,
    (hf.mono inter_subset_left).congr fun _ hx => hx.2.symm⟩

theorem eventually (h : Near f y) : ∀ᶠ z in 𝓝 y, Near f z := by
  obtain ⟨s,hs,hf⟩ := h
  exact (eventually_eventually_nhds.mpr hs).mono fun z hz => ⟨s,hz,hf⟩

theorem continuous_iff : Continuous f ↔ ∀ y, Near f y :=
  ⟨fun h _ => of_continuous h,fun h => continuous_iff_continuousAt.mpr fun y => (h y).at_point⟩

theorem on_open {s : Set Y} (hs : IsOpen s) (hy : y ∈ s) :
    Near (fun z : s => f z) ⟨y,hy⟩ ↔ Near f y := by
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨Subtype.val '' u,hs.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hu,
      (hs.isOpenEmbedding_subtypeVal.isInducing.continuousOn_image_iff).mpr h⟩
  intro h
  exact h.comp (of_continuous continuous_subtypeVal)

end Near

def pack {X : Type} [Groupoid.{0} X] {x y : X} (p : x ⟶ y) : Orbifold.Arrow X := ⟨x,y,p⟩

class Regular (A : Orbifold.Atlas) : Prop where
  comp : ∀ {Y : Type} [TopologicalSpace Y] {x y z : Y → A.Obj}
    (a : ∀ t, x t ⟶ y t) (b : ∀ t, y t ⟶ z t),
    Continuous (fun t => pack (a t)) → Continuous (fun t => pack (b t)) →
      Continuous (fun t => pack (a t ≫ b t))
  inv : ∀ {Y : Type} [TopologicalSpace Y] {x y : Y → A.Obj}
    (a : ∀ t, x t ⟶ y t),
    Continuous (fun t => pack (a t)) → Continuous (fun t => pack (CategoryTheory.inv (a t)))

abbrev ArrowNear (A : Orbifold.Atlas) {x y : Y → A.Obj} (a : ∀ t, x t ⟶ y t) (t : Y) :=
  Near (fun s => pack (a s)) t

namespace ArrowNear
variable {x y z : Y → A.Obj} {a : ∀ t, x t ⟶ y t} {b : ∀ t, y t ⟶ z t} {t : Y}

theorem src (h : ArrowNear A a t) : Near x t :=
  (Near.of_continuous A.source).comp h

theorem tgt (h : ArrowNear A a t) : Near y t :=
  (Near.of_continuous A.target).comp h

theorem unit (h : Near x t) : ArrowNear A (fun t => 𝟙 (x t)) t :=
  (Near.of_continuous A.unit).comp h

theorem mul [Regular A] (h : ArrowNear A a t) (k : ArrowNear A b t) :
    ArrowNear A (fun s => a s ≫ b s) t := by
  obtain ⟨s,hs,ha⟩ := h
  obtain ⟨u,hu,hb⟩ := k
  refine ⟨s ∩ u,inter_mem hs hu,continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  exact Regular.comp (A:=A) (fun z : ↥(s ∩ u) => a z) (fun z => b z)
    (continuousOn_iff_continuous_domRestrict.mp (ha.mono inter_subset_left))
    (continuousOn_iff_continuous_domRestrict.mp (hb.mono inter_subset_right))

theorem inverse [Regular A] (h : ArrowNear A a t) :
    ArrowNear A (fun s => inv (a s)) t := by
  obtain ⟨s,hs,ha⟩ := h
  exact ⟨s,hs,continuousOn_iff_continuous_domRestrict.mpr
    (Regular.inv (A:=A) (fun z : s => a z) (continuousOn_iff_continuous_domRestrict.mp ha))⟩

end ArrowNear

end LeanK6.Divisibility.RootComparison
end
