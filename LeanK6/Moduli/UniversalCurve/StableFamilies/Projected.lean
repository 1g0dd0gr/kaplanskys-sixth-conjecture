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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Distinguished
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

theorem geometric_lift (x : A.left) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra ℂ K)
      (u : space (spec K) ⟶ A), u.left (IsLocalRing.closedPoint K) = x := by
  let k := A.left.residueField x
  let K := AlgebraicClosure k
  let a : Spec (CommRingCat.of K) ⟶ A.left :=
    Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ A.left.fromSpecResidueField x
  let := (show ℂ →+* K from (Spec.preimage (a ≫ A.hom)).hom).toAlgebra
  refine ⟨K,inferInstance,inferInstance,inferInstance,overSite a,?_⟩
  exact A.left.fromSpecResidueField_apply x
    (Spec.map (CommRingCat.ofHom (algebraMap k K)) (IsLocalRing.closedPoint K))

namespace Window
open Windows

variable {m : ℕ} {T : Tree m} (hm : 2 ≤ m) (q : Slot T)

def projected : Set (M m).left :=
  Set.range ((onto hm q).left ≫ (Models.projection hm).left)

theorem projected_open : IsOpen (projected hm q) := by
  have := projection_flat hm
  have := projection_finitely_presented hm
  have := onto_open hm q
  exact ((onto hm q).left ≫ (Models.projection hm).left).isOpenMap.isOpen_range

theorem projected_sub : projected hm q ⊆ Set.range (baseChart T).left := by
  rintro _ ⟨y,rfl⟩
  exact ⟨(send (foot hm q)).left y,
    congrArg (fun a : space (patch hm q) ⟶ M m => a.left y) (square hm q).symm⟩

theorem projected_cover (x : (M m).left) :
    ∃ (T : Tree m) (q : Slot T), x ∈ projected hm q := by
  obtain ⟨K,_,_,_,u,h⟩ := geometric_lift (A:=M m) x
  obtain ⟨d,r⟩ := trivialize (classify hm (spec K) u)
  have e : FamilyOf.base (X:=spec K) hm d = u := by
    rw [FamilyOf.base,r,Equiv.symm_apply_apply]
  let y := (FamilyOf.mark (X:=spec K) hm d none).left (IsLocalRing.closedPoint K)
  obtain ⟨V,_,q,a,t⟩ := Geometry.pointed_chart hm d y
  exact ⟨_,q,(send a).left (IsLocalRing.closedPoint K),
    (congrArg (fun f : space (spec K) ⟶ M m => f.left (IsLocalRing.closedPoint K))
      (t.trans e)).trans h⟩

end Window

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
