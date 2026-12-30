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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtalePresentation
public import LeanK6.Moduli.Stacks.StackMaps.WeakRefinement
public import LeanK6.Moduli.Stacks.StackMaps.Objects

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra SiteCover Topology

namespace Bundled
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Set Filter

theorem small (x : Moduli.RootCurve m r) (V : Set (Moduli.RootCurve m r)) (h : V ∈ 𝓝 x) :
    ∃ U : Set (Moduli.RootCurve m r), x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U ∧ U ⊆ V := by
  let S := {y : Moduli.RootCurve m r | y.tree = x.tree}
  have o : IsOpen S := (isOpen_discrete {(show RootSpace.Label m from x.tree)}).preimage
    RootSpace.continuous_tree
  let p : S := ⟨x,rfl⟩
  have h' : Subtype.val ⁻¹' V ∈ 𝓝 p := continuous_subtypeVal.continuousAt h
  obtain ⟨U,hp,ho,hu,hs⟩ := (framed_smooth x.tree r Fact.out).exists_simple
    (framedComplex x.tree r).symm p h'
  refine ⟨Subtype.val '' U,⟨p,hp,rfl⟩,o.isOpenMap_subtypeVal U ho,?_,Set.image_subset_iff.mpr hs⟩
  exact (IsEmbedding.subtypeVal.homeomorphImage U).symm.toHomotopyEquiv.simplyConnectedSpace

theorem locally (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    LocallyPathConnectedSpace (RootSpace.atlas m r).Obj := by
  refine ⟨fun x => ⟨fun V => ?_⟩⟩
  constructor
  · intro h
    obtain ⟨U,t,o,s,e⟩ := small x V h
    exact ⟨U,⟨o.mem_nhds t,isPathConnected_iff_pathConnectedSpace.mpr inferInstance⟩,e⟩
  · rintro ⟨U,⟨h,_⟩,e⟩
    exact mem_of_superset h e

def weakOfCover {A : Orbifold.Atlas} [RootComparison.Regular A] {Y : Type}
    [TopologicalSpace Y] {f : C(Y,A.Obj)} (h : RootComparison.Covers A f)
    (s : ∀ x : A.Obj, ∀ V ∈ 𝓝 x, ∃ U : Set A.Obj, x ∈ U ∧ IsOpen U ∧
      SimplyConnectedSpace U ∧ U ⊆ V) :
    Orbifold.Atlas.WeakRefinement (Reindex.atlas A f) A where
  proj := Reindex.chart A f
  full := ⟨fun p => ⟨p,rfl⟩⟩
  faithful := ⟨fun e => e⟩
  sections := by
    apply (Reindex.chart A f).weakSections_of_germs s
    intro x
    obtain ⟨u,o,t,g,p,c⟩ := h x
    exact ⟨u,o.mem_nhds t,(Reindex.homeo A f).symm.toContinuousMap.comp g,p,c⟩
  continuous_family _ p q e := continuous_induced_rng.mpr (p.prodMk (q.prodMk e))
  ops := {
    inverse := fun {T _ x y g} h => RootComparison.Regular.inv g h
    compose := fun {T _ x y z g k} h e => RootComparison.Regular.comp g k h e }

def rootEquivalence (m r : ℕ) [Fact (2 ≤ m)] [NeZero r]
    [RootComparison.Regular (RootSpace.atlas m r)] :
    (Realization m r).Orb ≌ (RootSpace.atlas m r).Orb :=
  letI := locally m r
  (weakOfCover (covers m r) small).equivalence

def comparison (m r : ℕ) [Fact (2 ≤ m)] [NeZero r]
    [RootComparison.Regular (RootSpace.atlas m r)] :
    (presentation m r).atlas.Orb ≌ (RootSpace.atlas m r).Orb :=
  (orbifoldEquivalence m r).symm.trans (rootEquivalence m r)

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
