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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Effective
public import LeanK6.Moduli.RootStacks.AnalyticComparison.Equivalence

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

namespace Family
variable [Regular A] (F : Family A Y)

def includeOpen (u : Set Y) : C(u,Y) := ⟨Subtype.val,continuous_subtypeVal⟩

theorem locally_trivial (y : Y) :
    ∃ u : Set Y, IsOpen u ∧ y ∈ u ∧ ∃ x : C(u,A.Obj),
      Nonempty (trivial A x ≅ F.restrict (includeOpen u)) := by
  obtain ⟨s,hs,hf⟩ := F.near_chart y
  obtain ⟨u,hu,op,mem⟩ := mem_nhds_iff.mp (inter_mem hs (F.coherent y))
  let x : C(u,A.Obj) := ⟨fun t => (F.chart y t).base,
    continuousOn_iff_continuous_domRestrict.mp (hf.mono (hu.trans inter_subset_left))⟩
  refine ⟨u,op,mem,x,⟨asIso (show trivial A x ⟶ F.restrict (includeOpen u) from
    ⟨fun t => (F.chart y t).arrow,fun t => ?_⟩)⟩⟩
  have h : ArrowNear A (fun z => (F.chart y z).view (F.chart t z) (𝟙 _)) t.val :=
    (hu t.property).2
  refine (h.comp (Near.of_continuous continuous_subtypeVal)).congr
    (Filter.Eventually.of_forall fun t => ?_)
  simp [trivial,restrict,includeOpen,Frame.self,Frame.view,x]

end Family

structure Presentation (A : Orbifold.Atlas) [Regular A] : Prop where
  locally : ∀ {Y : Type} [TopologicalSpace Y] (F : Family A Y) (y : Y),
    ∃ u : Set Y, IsOpen u ∧ y ∈ u ∧ ∃ x : C(u,A.Obj),
      Nonempty (Family.trivial A x ≅ F.restrict (Family.includeOpen u))
  glues : ∀ {Y : Type} [TopologicalSpace Y] (S : Cover Y), (Descent.restriction A S).IsEquivalence

theorem presentation (A : Orbifold.Atlas) [Regular A] : Presentation A where
  locally := Family.locally_trivial
  glues _ := inferInstance

end LeanK6.Divisibility.RootComparison
end
