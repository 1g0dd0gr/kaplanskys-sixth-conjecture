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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineIrreducible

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

variable [IsAlgClosed K]

theorem image_in_branch (u : (line (spec K)).left ⟶ (Geometry.curve hm d).left) :
    ∃ V, Set.range u ⊆ locus hm d V := by
  have h : IsIrreducible (Set.range u) := by
    rw [← Set.image_univ]
    exact (irreducible_line K).image u u.continuous.continuousOn
  let t := (univ : Finset (Vtx d)).image (locus hm d)
  have o : ∀ z ∈ t, IsClosed z := by
    intro z hz
    obtain ⟨V,_,rfl⟩ := mem_image.mp hz
    exact isClosed_locus hm d V
  have c : Set.range u ⊆ ⋃₀ (↑t : Set _) := by
    intro y _
    obtain ⟨V,k⟩ := joint hm d y
    exact Set.mem_sUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ V),k⟩
  obtain ⟨z,hz,k⟩ := isIrreducible_iff_sUnion_isClosed.mp h t o c
  obtain ⟨V,_,rfl⟩ := mem_image.mp hz
  exact ⟨V,k⟩

theorem line_point (x : (line (spec K)).left) (hx : IsClosed {x}) :
    ∃ z : PLine K, (constant z).left (IsLocalRing.closedPoint K) = x := by
  let q := standard K
  have : LocallyOfFiniteType (proj (spec K)).left := lft le_rfl q
  obtain ⟨u,r⟩ := (Rational.closed (proj (spec K))).surjective ⟨x,hx⟩
  obtain ⟨p,rfl⟩ := (indexed le_rfl q).surjective u
  let z := ProjectiveLine.coordinate q p
  have e : constant z = (indexed le_rfl q p).val := by
    rw [indexed_apply]
    exact congrArg (FamilyOf.raw (X:=spec K) le_rfl q (𝟙 (spec K)))
      ((ProjectiveLine.coordinate q).symm_apply_apply p)
  exact ⟨z,by rw [e]; exact congrArg Subtype.val r⟩

theorem ext_line {Y : Scheme.{0}} (b : Y ⟶ (space (spec K)).left)
    [IsSeparated b] [LocallyOfFiniteType b] {r s : (line (spec K)).left ⟶ Y}
    (u : r ≫ b = (proj (spec K)).left) (v : s ≫ b = (proj (spec K)).left)
    (h : ∀ z : PLine K, (constant z).left ≫ r = (constant z).left ≫ s) : r = s := by
  have : LocallyOfFiniteType (r ≫ b) := u.symm ▸ lft le_rfl (standard K)
  have : AlgebraicGeometry.IsReduced (line (spec K)).left := reduced le_rfl (standard K)
  apply AlgebraicGeometry.ext_of_apply_eq (K:=K) b Set.univ isOpen_univ.isLocallyClosed
    dense_univ _ (u.trans v.symm)
  intro x _ hx
  obtain ⟨z,rfl⟩ := line_point x hx
  exact congrArg (fun a : (space (spec K)).left ⟶ Y => a (IsLocalRing.closedPoint K)) (h z)

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
