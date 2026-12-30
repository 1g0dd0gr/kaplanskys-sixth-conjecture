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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.SmoothWindow
public import LeanK6.Moduli.UniversalCurve.StableFamilies.SeparatedMarks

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

section
variable {X Y S T : Scheme.{0}}

def SmoothCurveAt (p : X ⟶ S) (a : X) : Prop :=
  ∃ (U : Scheme.{0}) (i : U ⟶ X), IsOpenImmersion i ∧ a ∈ Set.range i ∧
    SmoothOfRelativeDimension 1 (i ≫ p)

theorem SmoothCurveAt.pull {p : X ⟶ S} {q : Y ⟶ T} {f : X ⟶ Y} {g : S ⟶ T}
    (u : IsPullback p f g q) {a : X} (e : SmoothCurveAt q (f a)) : SmoothCurveAt p a := by
  obtain ⟨U,i,_,⟨y,k⟩,v⟩ := e
  obtain ⟨z,l,_⟩ := Scheme.Pullback.exists_preimage_pullback a y k.symm
  exact ⟨_,pullback.fst f i,inferInstance,⟨z,l⟩,
    MorphismProperty.of_isPullback (P:=@SmoothOfRelativeDimension 1)
      ((IsPullback.of_hasPullback f i).paste_horiz u).flip v⟩

theorem SmoothCurveAt.mem {p : X ⟶ S} [LocallyOfFinitePresentation p] {a : X}
    (e : SmoothCurveAt p a) : a ∈ p.smoothLocus := by
  obtain ⟨U,i,_,⟨y,rfl⟩,v⟩ := e
  have := SmoothOfRelativeDimension.smooth 1 (i ≫ p)
  change y ∈ i ⁻¹ᵁ p.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial

end

variable {m : ℕ} (hm : 2 ≤ m)

theorem marking_smooth (i : Option (Fin m)) (x : (M m).left) :
    SmoothCurveAt (Models.projection hm).left ((Models.marking hm i).left x) := by
  obtain ⟨T,h⟩ := Window.projection_chart hm i x
  exact ⟨_,_,Window.onto_open hm _,h,Window.marked_smooth hm i T⟩

namespace Pull
variable (x : A ⟶ M m) (i : Option (Fin m))

theorem mark_smooth (a : A.left) :
    SmoothCurveAt (π hm x).left ((mark hm x i).left a) := by
  apply SmoothCurveAt.pull (cartesian hm x).flip
  rw [show (total hm x).left ((mark hm x i).left a) = (Models.marking hm i).left (x.left a)
    from congrArg (fun f : A ⟶ C m => f.left a) (mark_total hm x i)]
  exact marking_smooth hm i _

theorem contained :
    let := locally_finitely_presented hm x
    Set.range (mark hm x i).left ⊆ (π hm x).left.smoothLocus := by
  rintro _ _ ⟨a,rfl⟩
  exact (mark_smooth hm x i a).mem

end Pull

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
