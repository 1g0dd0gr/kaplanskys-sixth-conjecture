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

public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedTests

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

variable {m : ℕ} (hm : 2 ≤ m) (x x' : B ⟶ M m)
include hm

theorem neighborhood_data (b : B.left) :
    ∃ (X : Site) (t : space X ⟶ B) (d : Data m X.unop),
      IsOpenImmersion t.left ∧ b ∈ Set.range t.left ∧ t ≫ x = FamilyOf.base hm d := by
  obtain ⟨T,q,r⟩ := Window.projected_cover hm (x.left b)
  obtain ⟨X,t,d,i,l,_,c⟩ := model_open hm x T b (Window.projected_sub hm q r)
  exact ⟨X,t,d,i,l,c⟩

theorem common_data (b : B.left) :
    ∃ (X : Site) (t : space X ⟶ B) (d d' : Data m X.unop),
      IsOpenImmersion t.left ∧ b ∈ Set.range t.left ∧
      t ≫ x = FamilyOf.base hm d ∧ t ≫ x' = FamilyOf.base hm d' := by
  obtain ⟨Y,u,c,i,⟨z,r⟩,w⟩ := neighborhood_data hm x b
  obtain ⟨X,v,d',j,⟨l,h⟩,w'⟩ := neighborhood_data hm (u ≫ x') z
  obtain ⟨g,e⟩ := send_surjective v
  refine ⟨X,v ≫ u,imageOf c g,d',?_,⟨l,(congrArg u.left h).trans r⟩,?_,?_⟩
  · exact inferInstanceAs (IsOpenImmersion (v.left ≫ u.left))
  · apply (classify hm X).injective
    rw [Category.assoc,w,← e,FamilyOf.along,FamilyOf.base,Equiv.apply_symm_apply]
  · rw [Category.assoc,w']

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
