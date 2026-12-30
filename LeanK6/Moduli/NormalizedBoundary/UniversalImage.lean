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

public import LeanK6.Moduli.NormalizedBoundary.UniversalExtend
public import LeanK6.Moduli.NormalizedBoundary.UniversalClutch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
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

open LeanK6.PeriodMaps.Spheres SiteCover
open scoped CategoryTheory.Prod

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)


theorem clutch_essential (W : Ambient n r S) :
    appears (joinMap J r) W = Gerbe.essential J W := by
  apply le_antisymm
  · rintro T f ⟨x,u⟩
    exact ⟨x.1,x.2,u⟩
  rintro T f ⟨x,y,u⟩
  exact ⟨(x,y),u⟩

theorem clutch_extension {W : Ambient n r S} (h : Gerbe.essential J W ∈ etaleTopology S) :
    ∃! e : Fiber W, Extends (joinMap J r) e := by
  apply (clutch_unique J r).extend
  · exact fun ⦃_⦄ ⦃_ _⦄ u => (clutch_presents J r).connected u
  rwa [clutch_essential]

theorem clutch_label {L : source t s r ⟶ diagram n r} (a : L ≫ forget n r ≅ joinMap J r)
    (x : Ambient t r S) (y : Ambient s r S) :
    (send L (S:=S) (x,y)).components = Components.oneAt S.unop (Sew.Band.seamCut J) :=
  (clutch_unique J r).same a (clutchFactor J r) (S:=S) (x,y)

theorem clutch_image {L : source t s r ⟶ diagram n r} (a : L ≫ forget n r ≅ joinMap J r)
    (Z : Object n r S) : imageOf L Z = image J Z := by
  rw [(clutch_unique J r).same_image a (clutchFactor J r)]
  apply le_antisymm
  · rintro T f ⟨x,u⟩
    exact ⟨x.1,x.2,u⟩
  rintro T f ⟨x,y,u⟩
  exact ⟨(x,y),u⟩

theorem clutch_image_cover {L : source t s r ⟶ diagram n r} (a : L ≫ forget n r ≅ joinMap J r)
    (Z : Object n r S) :
    imageOf L Z ∈ etaleTopology S ↔ Z.components = Components.oneAt S.unop (Sew.Band.seamCut J) := by
  rw [clutch_image J a,image_cover]

theorem extension_image {W : Ambient n r S} (e : Fiber W) (he : Extends (joinMap J r) e)
    {L : source t s r ⟶ diagram n r} (a : L ≫ forget n r ≅ joinMap J r) :
    imageOf L ⟨W,e.val,e.property⟩ = Gerbe.essential J W := by
  apply le_antisymm
  · rintro T f ⟨x,⟨u⟩⟩
    exact ⟨x.1,x.2,⟨onObj a.inv x ≫ u.map⟩⟩
  rintro T f ⟨x,y,⟨u⟩⟩
  exact ⟨(x,y),⟨⟨onObj a.hom (S:=T) (x,y) ≫ u,(he L a f (x,y) u).symm⟩⟩⟩

theorem fixed_of_presented {W : Ambient n r S} (h : Gerbe.essential J W ∈ etaleTopology S) :
    Fixed (Sew.Band.seamCut J) W := by
  obtain ⟨e,he,_⟩ := clutch_extension J h
  obtain ⟨L,a,_⟩ := clutch_unique J r
  let Z : Object n r S := ⟨W,e.val,e.property⟩
  refine ⟨Z,rfl,(clutch_image_cover J a Z).mp ?_⟩
  rwa [show imageOf L Z = Gerbe.essential J W from extension_image J e he a]

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
