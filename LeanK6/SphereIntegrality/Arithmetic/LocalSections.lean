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

public import LeanK6.SphereIntegrality.Arithmetic.CoverCohomologyPrimitive

@[expose] public section

/-! # Local affine sections at the open and the boundary

Interior neighborhoods can be chosen with all loops null in the
ambient open variety. At a boundary point it suffices to find an affine
fixed point for the monodromy of a punctured chart. The resulting open
cover is indexed by points of the compactification.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
open Atlas Topology Set
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 145000

variable {X Y Z I K V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Field K] [AddCommGroup V] [Module K V] {o : X}

theorem loop_in_chart (f : C(Z,X)) (e : IsOpenEmbedding f) (z : Z)
    (q : Path (f z) (f z)) (h : ∀ t, q t ∈ Set.range f) :
    ∃ u : Path z z, u.map f.continuous = q := by
  choose a ha using h
  have c : Continuous a := e.isInducing.continuous_iff.mpr
    ((show f ∘ a = ⇑q from funext ha).symm ▸ q.continuous)
  let u : Path z z := ⟨⟨a,c⟩,e.injective ((ha 0).trans q.source),
    e.injective ((ha 1).trans q.target)⟩
  exact ⟨u,Path.ext (funext ha)⟩

variable (a : ∀ x : X, Path o x) (P : Period K (FundamentalGroup X o) V)

theorem primitive_in_chart [PathConnectedSpace Z] (f : C(Z,X))
    (e : IsOpenEmbedding f) (z : Z) (v : V)
    (fixed : ∀ u : Path z z, P.act (loop a (u.map f.continuous)) v = v) :
    ∃ s, Primitive a P (Set.range f) s := by
  apply primitive_of_fixed a P (isPathConnected_range f.continuous) _ (Set.mem_range_self z) v
  intro q h
  obtain ⟨u,rfl⟩ := loop_in_chart f e z q h
  exact fixed u

def SmallLoops (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ PathConnectedSpace U ∧
    ∀ z : U, ∀ p : Path z z,
      (p.map continuous_subtype_val).Homotopic (Path.refl z.val)

theorem interior (small : SmallLoops X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f, Primitive a P U f := by
  obtain ⟨U,op,hx,pc,h⟩ := small x
  let f : C(U,X) := ⟨_,continuous_subtype_val⟩
  have prim : ∃ s, Primitive a P (Set.range f) s := by
    apply primitive_in_chart a P f op.isOpenEmbedding_subtypeVal ⟨x,hx⟩ 0
    intro q
    rw [loop_hom a (h _ q),loop_refl,P.act_one]
  rw [show Set.range f = U from Subtype.range_coe] at prim
  exact ⟨U,op,hx,prim⟩

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (D : Charts X (V ≃ₗ[K] V) I) (j : C(X,Y))

theorem principal_of_sections (lin : P.T = Changes.algebra D o)
    (small : SmallLoops X) (emb : IsOpenEmbedding j)
    (boundary : ∀ y : ↥((Set.range j)ᶜ), ∃ U : Set Y, IsOpen U ∧ y.val ∈ U ∧
      ∃ f, Primitive (stem o) P (j ⁻¹' U) f)
    (zero : ∀ U : Cover Y Y, Subsingleton (H1 D j U)) : P.Principal := by
  have local_primitive (y : Y) : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ f, Primitive (stem o) P (j ⁻¹' U) f := by
    by_cases h : y ∈ Set.range j
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨O,op,hx,t⟩ := interior (stem o) P small x
      refine ⟨j '' O,emb.isOpenMap O op,⟨x,hx,rfl⟩,?_⟩
      rwa [Set.preimage_image_eq _ emb.injective]
    exact boundary ⟨y,h⟩
  choose U op covers f hf using local_primitive
  let W : Cover Y Y := ⟨U,op,fun y => ⟨y,covers y⟩⟩
  obtain ⟨s,hs⟩ := glue D (stem o) P j W lin f hf (zero W)
  exact principal_of_primitive P s hs

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
end
