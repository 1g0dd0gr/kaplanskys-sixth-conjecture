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

public import LeanK6.Moduli.UniversalCurve.Components.TreeRecognition
public import Mathlib.Topology.Sets.OpenCover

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

theorem irreducible_chart (K : Type) [Field K] [Algebra ℂ K] (i : Bool) :
    IsIrreducible (Set.range (ProjectiveLine.ι (spec K) i).left) := by
  have : IrreducibleSpace (space (ProjectiveLine.affine (spec K))).left :=
    inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of (Polynomial K))))
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _
    (ProjectiveLine.ι (spec K) i).left.continuous.continuousOn

theorem common_point (K : Type) [Field K] [Algebra ℂ K] :
    ∃ x : (line (spec K)).left, ∀ i : Bool, x ∈ Set.range (ProjectiveLine.ι (spec K) i).left := by
  let a := (parameters (spec K) (spec K)).symm ⟨𝟙 _,1⟩
  let y := (send a).left (IsLocalRing.closedPoint K)
  refine ⟨(ProjectiveLine.ι (spec K) false).left y,?_⟩
  intro i
  cases i
  · exact ⟨y,rfl⟩
  have e := (ProjectiveLine.transition a a).mpr ⟨rfl,by
    unfold a
    rw [Equiv.apply_symm_apply]
    exact one_mul _⟩
  exact ⟨y,congrArg (fun v : space (spec K) ⟶ line (spec K) => v.left
    (IsLocalRing.closedPoint K)) e.symm⟩

theorem irreducible_line (K : Type) [Field K] [Algebra ℂ K] :
    IsIrreducible (Set.univ : Set (line (spec K)).left) := by
  obtain ⟨x,k⟩ := common_point K
  let U (i : Bool) := (ProjectiveLine.ι (spec K) i).left.opensRange
  refine ⟨⟨x,trivial⟩,IsPreirreducible.of_subset_iUnion (U:=U) ?_ ?_ isOpen_univ ?_⟩
  · intro i j _ h
    exact Set.disjoint_left.mp (TopologicalSpace.Opens.coe_disjoint.mpr h) (k i) (k j)
  · intro i
    exact (irreducible_chart K i).2
  · intro y _
    obtain ⟨i,z,t⟩ := ProjectiveLine.joint (X:=spec K) y
    exact Set.mem_iUnion.mpr ⟨i,z,t⟩

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
