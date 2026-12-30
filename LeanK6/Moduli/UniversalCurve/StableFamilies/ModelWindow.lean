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
public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalEquations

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

open Windows

variable {m : ℕ} (hm : 2 ≤ m) {p : A ⟶ B} (x : B ⟶ M m) (f : A ⟶ C m)
variable (u : IsPullback p f x (Models.projection hm))

include u in
theorem model_window (a : A.left) :
    ∃ (X : Site) (t : space X ⟶ B) (d : Data m X.unop) (T : Tree m) (h : d.Fits T) (q : Slot T)
      (j : FamilyOf.curve hm d ⟶ A), IsOpenImmersion t.left ∧
      IsPullback j (FamilyOf.π hm d) p t ∧ j ≫ f = FamilyOf.total hm d ∧
      IsOpenImmersion j.left ∧ a ∈ Set.range (RelativeChart.ι hm h q ≫ j).left := by
  obtain ⟨⟨T,q⟩,z,e⟩ := (Window.atlas hm).jointly ((Window.schemeIso hm).inv (f.left a))
  have k : (Window.onto hm q).left z = f.left a := by
    change (Window.schemeIso hm).hom (((Window.atlas hm).into ⟨T,q⟩).left z) = f.left a
    rw [e]
    exact congrArg (fun v : (C m).left ⟶ (C m).left => v (f.left a)) (Window.schemeIso hm).inv_hom_id
  have l : x.left (p.left a) ∈ Set.range (baseChart T).left := by
    apply Window.projected_sub hm q
    refine ⟨z,?_⟩
    rw [Scheme.Hom.comp_apply,k]
    exact congrArg (fun v : A ⟶ M m => v.left a) u.w.symm
  obtain ⟨X,t,d,i,⟨b,r⟩,h,w⟩ := model_open hm x T (p.left a) l
  obtain ⟨j,v,c⟩ := model_at hm x f u t d w
  have o : IsOpenImmersion j.left :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (v.map (Over.forget _)).flip i
  refine ⟨X,t,d,T,h,q,j,i,v,c,o,?_⟩
  obtain ⟨y,yj,_⟩ := Scheme.exists_preimage_of_isPullback (v.map (Over.forget _)) a b r.symm
  have yt : (FamilyOf.total hm d).left y = (Window.onto hm q).left z := by
    rw [← c,k]
    exact congrArg f.left yj
  obtain ⟨w,l,_⟩ := Scheme.exists_preimage_of_isPullback
    ((RelativeChart.cartesian hm h q).map (Over.forget _)) y z yt
  exact ⟨w,(congrArg j.left l).trans yj⟩

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
