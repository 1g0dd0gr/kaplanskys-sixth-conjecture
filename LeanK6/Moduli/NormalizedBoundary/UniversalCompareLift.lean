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

public import LeanK6.Moduli.NormalizedBoundary.UniversalProperty

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

variable {F : X ⟶ (roots m r).diagram} {D : Cut m} {W : Ambient m r S}

theorem UniqueLift.compare (h : UniqueLift F) {L K : X ⟶ diagram m r}
    (a : L ≫ forget m r ≅ F) (b : K ≫ forget m r ≅ F) :
    ∃! β : L ≅ K, whiskerRightIso β (forget m r) ≪≫ b = a := by
  let A : Mappings F := CostructuredArrow.mk a.hom
  let B : Mappings F := CostructuredArrow.mk b.hom
  have e : Mappings.system A = Mappings.system B :=
    ((uniqueLift_iff F).mp h).unique trivial trivial
  let E := Mappings.discrete F
  let k : A ≅ B := E.functor.preimageIso (eqToIso (congrArg Discrete.mk e))
  let β : L ≅ K := (CostructuredArrow.proj _ _).mapIso k
  refine ⟨β,Iso.ext (CostructuredArrow.w k.hom),?_⟩
  intro v hv
  let u : A ⟶ B := CostructuredArrow.homMk v.hom (congrArg Iso.hom hv)
  exact Iso.ext (congrArg (fun z : A ⟶ B => z.left) (Mappings.ext u k.hom))

theorem UniqueLift.same (h : UniqueLift F) {L K : X ⟶ diagram m r}
    (a : L ≫ forget m r ≅ F) (b : K ≫ forget m r ≅ F) (x : Test X S) :
    (send L x).components = (send K x).components :=
  (arrow (h.compare a b).choose.hom x).agree

def imageOf (L : X ⟶ diagram m r) (Z : Object m r S) : Sieve S where
  arrows := fun {T} f => ∃ x : Test X T, Nonempty (send L x ⟶ Z.restrict f)
  downward_closed := by
    rintro T U f ⟨x,⟨u⟩⟩ g
    exact ⟨(res X g).obj x,⟨transition L x g ≫ (Object.pull m r g).map u⟩⟩

theorem image_congr {L K : X ⟶ diagram m r} (i : L ≅ K) (Z : Object m r S) :
    imageOf L Z = imageOf K Z := by
  apply le_antisymm
  · rintro T f ⟨x,⟨u⟩⟩
    exact ⟨x,⟨arrow i.inv x ≫ u⟩⟩
  rintro T f ⟨x,⟨u⟩⟩
  exact ⟨x,⟨arrow i.hom x ≫ u⟩⟩

theorem UniqueLift.same_image (h : UniqueLift F) {L K : X ⟶ diagram m r}
    (a : L ≫ forget m r ≅ F) (b : K ≫ forget m r ≅ F) (Z : Object m r S) :
    imageOf L Z = imageOf K Z := image_congr (h.compare a b).choose Z

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
