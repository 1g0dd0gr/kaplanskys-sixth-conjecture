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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.OwnAxis

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

theorem crossing_sets {P I : Type} [TopologicalSpace P] [PreconnectedSpace P] [Finite I]
    (U : I → Set P) (closed : ∀ i, IsClosed (U i))
    (cover : ∀ x : P, ∃ i, x ∈ U i) (ne : ∀ i, (U i).Nonempty)
    (side : I → Prop) (a b : I) (ha : side a) (hb : ¬ side b) :
    ∃ i j x, side i ∧ ¬ side j ∧ x ∈ U i ∧ x ∈ U j := by
  let L := ⋃ i : {i // side i}, U i.val
  let R := ⋃ i : {i // ¬ side i}, U i.val
  have l : IsClosed L := isClosed_iUnion_of_finite fun i : {i // side i} => closed i.val
  have r : IsClosed R := isClosed_iUnion_of_finite fun i : {i // ¬ side i} => closed i.val
  have c : Set.univ ⊆ L ∪ R := by
    intro x _
    obtain ⟨i,k⟩ := cover x
    by_cases h : side i
    · exact .inl (Set.mem_iUnion.mpr ⟨⟨i,h⟩,k⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨⟨i,h⟩,k⟩)
  obtain ⟨v,k⟩ := ne a
  obtain ⟨w,t⟩ := ne b
  have u : IsPreconnected (Set.univ : Set P) := isPreconnected_univ
  obtain ⟨x,_,e,g⟩ := isPreconnected_closed_iff.mp u L R l r c
    ⟨v,trivial,Set.mem_iUnion.mpr ⟨⟨a,ha⟩,k⟩⟩ ⟨w,trivial,Set.mem_iUnion.mpr ⟨⟨b,hb⟩,t⟩⟩
  obtain ⟨i,q⟩ := Set.mem_iUnion.mp e
  obtain ⟨j,z⟩ := Set.mem_iUnion.mp g
  exact ⟨i.val,j.val,x,i.property,j.property,q,z⟩

omit [Algebra ℂ K] in
theorem cut_edge (N : Edge d) (s : V.val ⊆ N.val.val)
    (t : ¬ W.val ⊆ N.val.val) (h : Adjacent d V W) :
    V = N.val ∧ W = upper d N := by
  rcases h with ⟨M,rfl,rfl⟩ | ⟨M,rfl,rfl⟩
  · have e : M.val = N.val := by
      apply Subtype.ext
      by_contra k
      exact t ((Data.Field.reconstruct d).parent_le M
        (T:=N.val) (ssubset_of_subset_of_ne s k))
    exact ⟨e,congrArg (upper d) (Subtype.ext e)⟩
  · exact (t ((ascend d M).1.trans s)).elim

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
