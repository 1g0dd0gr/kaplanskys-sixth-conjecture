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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionLifting
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionNeighborhood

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

namespace ProjectionUnique

variable {m : ℕ} (hm : 2 ≤ m) (rigid : ProjectionUnique hm) {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable (sec : ∀ i, s i ≫ p = 𝟙 B)
variable (x : B ⟶ M m) (f : A ⟶ C m)
variable (u : IsPullback p f x (Models.projection hm))
variable (k : ∀ i, s i ≫ f = x ≫ Models.marking hm i)

variable (x' : B ⟶ M m) (f' : A ⟶ C m)
variable (u' : IsPullback p f' x' (Models.projection hm))
variable (k' : ∀ i, s i ≫ f' = x' ≫ Models.marking hm i)

include rigid sec u k u' k'

theorem total_on_open (a : A.left) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ A.left), IsOpenImmersion j ∧
      a ∈ Set.range j ∧ j ≫ f.left = j ≫ f'.left := by
  obtain ⟨X,t,d,d',i,⟨z,r⟩,w,w'⟩ := common_data hm x x' (p.left a)
  obtain ⟨j,e,c⟩ := model_at hm x f u t d w
  have o : IsOpenImmersion j.left :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (e.map (Over.forget _)).flip i
  obtain ⟨y,b,_⟩ := Scheme.exists_preimage_of_isPullback (e.map (Over.forget _)) a z r.symm
  exact ⟨_,j.left,o,⟨y,b⟩,congrArg (fun g : FamilyOf.curve hm d ⟶ C m => g.left)
    (total_at hm rigid sec x f u k x' f' u' k' t d d' w w' j e c)⟩

theorem unique_family : x = x' ∧ f = f' := by
  choose Z j o r d using total_on_open hm rigid sec x f u k x' f' u' k'
  let c : A.left.OpenCover := {
    I₀ := A.left, X := Z, f := j
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun a => ⟨a,r a⟩,o⟩ }
  have l : f = f' := over_ext (c.hom_ext _ _ d)
  refine ⟨?_,l⟩
  have h := u.w
  rw [l,← u'.w] at h
  exact (show x = s none ≫ p ≫ x by rw [← Category.assoc,sec,Category.id_comp]).trans
    (by rw [h,← Category.assoc,sec,Category.id_comp])

end ProjectionUnique

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
