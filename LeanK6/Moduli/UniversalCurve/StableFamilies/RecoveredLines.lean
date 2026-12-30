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

public import LeanK6.Moduli.UniversalCurve.Components.CentralImage
public import LeanK6.Moduli.UniversalCurve.StableFamilies.TransportLines
public import LeanK6.Moduli.UniversalCurve.StableFamilies.TestLines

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

open Components Change
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {t : space (spec K) ⟶ B}
namespace TestLines
variable (L : TestLines p t m) (C : Contraction.System p s)

variable [IsAlgClosed K] {d : Data m K}
variable (hm : 2 ≤ m) (j : Geometry.curve hm d ⟶ A)
variable (e : IsPullback j (Geometry.π hm d) p t)
variable (h : j ≫ C.comparison.universal hm = FamilyOf.total (X:=spec K) hm d)

def recovered : TestLines p t m where
  reduced := PresentedFiber.reduced_of_model hm j e
  connected := PresentedFiber.connected_of_model hm j e
  map D := Geometry.central hm d D ≫ e.isoPullback.hom
  base D := by
    rw [Category.assoc,show e.isoPullback.hom ≫ Change.toBase p t = Geometry.π hm d
      from e.isoPullback_hom_snd,Geometry.central_over]
  cover x := by
    obtain ⟨y,rfl⟩ := PresentedFiber.onto hm j e x
    obtain ⟨D,z,rfl⟩ := Geometry.central_cover hm d y
    exact ⟨D,z,rfl⟩

def placed (d : Data m K) (E : Distance m) (z : PLine K) : Data.Curve d :=
  component d (RingHom.id K) (median d E) ((turn d (RingHom.id K) E).symm z)

theorem point_recovered (E : Distance m) (z : PLine K) :
    (recovered hm j e).point E z =
      FamilyOf.raw (X:=spec K) hm d (𝟙 (spec K)) (placed d E z) ≫ j := by
  rw [point,lift]
  change (Geometry.constant z ≫ Geometry.central hm d E ≫ e.isoPullback.hom) ≫
    Change.original p t = _
  rw [Category.assoc,Category.assoc,
    show e.isoPullback.hom ≫ Change.original p t = j from e.isoPullback_hom_fst,
    ← Category.assoc,Geometry.constant,Geometry.central_point]
  rfl

theorem unequal (D E : Distance m)
    (q : ¬ Set.range ((recovered hm j e).map E).left ⊆
      Set.range ((recovered hm j e).map D).left) : median d E ≠ median d D := by
  intro a
  apply q
  rintro _ ⟨x,rfl⟩
  have v : (Geometry.central hm d E).left x ∈ Set.range (Geometry.central hm d D).left := by
    rw [Geometry.central_range,← a,← Geometry.central_range]
    exact ⟨x,rfl⟩
  obtain ⟨y,k⟩ := v
  exact ⟨y,congrArg e.isoPullback.hom.left k⟩

include h in
theorem movement (E : Distance m) (z : PLine K) :
    C.comparison.moving ((recovered hm j e).point E z) =
      (embed (S:=spec K) d (placed d E z)).val := by
  rw [← C.comparison.moving_test hm,point_recovered,Category.assoc,h]
  exact congrArg Subtype.val (FamilyOf.points_realize (X:=spec K) hm d
    (𝟙 (spec K)) (placed d E z))

end TestLines

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
