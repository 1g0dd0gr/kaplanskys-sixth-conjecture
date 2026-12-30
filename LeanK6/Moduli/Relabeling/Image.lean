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

public import LeanK6.Moduli.Relabeling.BranchAction
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeBand

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open NormalizedBoundary LeanK6.PeriodMaps.Spheres
open Gerbe

namespace Action

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
variable (F : Action n r) (J : Join t s n a)
variable {X X' : On t r S} {Y Y' : On s r S}
variable {D : Cut n}
local notation "P" => project J r S

def glue (S : Site) : On t r S × On s r S ⥤ On n r S :=
  project J r S ⋙ F.lift S

theorem glue_pull (f : T ⟶ S) :
    F.glue J S ⋙ Section.pull (roots n r) f =
      restrictPair (t:=t) (s:=s) (r:=r) f ⋙ F.glue J T := rfl

def image (W : On n r S) : Sieve S where
  arrows := fun {_T} f => ∃ (X : On t r _T) (Y : On s r _T),
    Nonempty ((F.glue J _T).obj (X,Y) ⟶ W.restrict f)
  downward_closed := by
    rintro T U f ⟨x,y,⟨u⟩⟩ g
    exact ⟨x.restrict g,y.restrict g,⟨u.restrict g⟩⟩

theorem image_map {W V : On n r S} (u : W ⟶ V) :
    F.image J W ≤ F.image J V := by
  rintro T f ⟨x,y,⟨h⟩⟩
  exact ⟨x,y,⟨h ≫ u.restrict f⟩⟩

variable [hF : ∀ Z : Site, (F.lift Z).IsEquivalence]

include hF in
theorem image_lift (W : On n r S) :
    F.image J ((F.lift S).obj W) = essential J W := by
  apply le_antisymm
  · rintro T f ⟨x,y,⟨h⟩⟩
    exact ⟨x,y,⟨(F.lift T).preimage (X:=(project J r T).obj (x,y)) (Y:=W.restrict f) h⟩⟩
  rintro T f ⟨x,y,⟨h⟩⟩
  exact ⟨x,y,⟨(F.lift T).map h⟩⟩

include hF in
theorem image_iff (h : F.Carries (Sew.Band.seamCut J) D) (W : On n r S) :
    Fixed D W ↔ F.image J W ∈ etaleTopology S := by
  let X := (F.lift S).objPreimage W
  let e : (F.lift S).obj X ≅ W := (F.lift S).objObjPreimageIso W
  have w := le_antisymm (F.image_map J e.hom) (F.image_map J e.inv)
  rw [← w,F.image_lift,← fixed_transport e.hom,← F.fixed_iff h]
  exact boundary_iff J X

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
