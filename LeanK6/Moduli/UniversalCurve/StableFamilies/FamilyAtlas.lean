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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RestoredChart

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

namespace Comparison

variable {m : ℕ} {p : A ⟶ B} (R : Comparison m p) (hm : 2 ≤ m)

open Windows

variable {T : Tree m} (q : Slot T)

theorem cover_curve_model (x : (Pull.curve hm (R.classifier hm)).left) :
    ∃ (T : Tree m) (q : Slot T), x ∈ Set.range (R.model hm q).left := by
  let y := (Pull.total hm (R.classifier hm)).left x
  obtain ⟨⟨T,q⟩,z,e⟩ := (Window.atlas hm).jointly ((Window.schemeIso hm).inv y)
  have k : (Window.onto hm q).left z = y := by
    change (Window.schemeIso hm).hom (((Window.atlas hm).into ⟨T,q⟩).left z) = y
    rw [e]
    exact congrArg (fun f : (C m).left ⟶ (C m).left => f y) (Window.schemeIso hm).inv_hom_id
  obtain ⟨w,_,l⟩ := Scheme.exists_preimage_of_isPullback
    ((R.cartesian hm q).map (Over.forget _)) z x k
  exact ⟨T,q,w,l⟩

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (h : R.Recognized)

theorem curve_cover (x : A.left) :
    ∃ (T : Tree m) (q : Slot T), x ∈ Set.range (R.into hm q h).left := by
  obtain ⟨T,q,y,k⟩ := R.cover_curve_model hm ((R.iso hm h).hom.left x)
  refine ⟨T,q,y,?_⟩
  change (R.iso hm h).inv.left ((R.model hm q).left y) = x
  rw [k]
  exact congrArg (fun f : A ⟶ A => f.left x) (R.iso hm h).hom_inv_id

def region : Set B.left := Set.range ((R.into hm q h).left ≫ p.left)

theorem region_open : IsOpen (R.region hm q h) :=
  ((R.into hm q h).left ≫ p.left).isOpenMap.isOpen_range

theorem region_iff (x : B.left) :
    x ∈ R.region hm q h ↔ (R.classifier hm).left x ∈ Window.projected hm q := by
  change x ∈ Set.range (R.into hm q h ≫ p).left ↔ _
  rw [R.into_base]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(R.top hm q).left y,
      congrArg (fun u : R.patch hm q ⟶ M m => u.left y) (R.patch_square hm q).symm⟩
  · rintro ⟨y,k⟩
    obtain ⟨z,e,_⟩ := Scheme.exists_preimage_of_isPullback
      ((IsPullback.of_hasPullback (R.classifier hm)
        (Window.onto hm q ≫ Models.projection hm)).map (Over.forget _)) x y k.symm
    exact ⟨z,e⟩

theorem region_cover (x : B.left) :
    ∃ (T : Tree m) (q : Slot T), x ∈ R.region hm q h := by
  obtain ⟨T,q,k⟩ := Window.projected_cover hm ((R.classifier hm).left x)
  exact ⟨T,q,(R.region_iff hm q h x).mpr k⟩

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
