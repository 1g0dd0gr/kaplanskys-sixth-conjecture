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

public import LeanK6.Moduli.NormalizedBoundary.UniversalCompare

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

variable {F : X ⟶ (roots m r).diagram}

def UniqueLift (F : X ⟶ (roots m r).diagram) : Prop :=
  ∃ (L : X ⟶ diagram m r) (α : L ≫ forget m r ≅ F),
    ∀ (G : X ⟶ diagram m r) (γ : G ≫ forget m r ≅ F),
      ∃! β : G ≅ L, whiskerRightIso β (forget m r) ≪≫ α = γ

theorem lift_iff (F : X ⟶ (roots m r).diagram) :
    (∃ L : X ⟶ diagram m r, Nonempty (L ≫ forget m r ≅ F)) ↔ Nonempty (System F) := by
  constructor
  · rintro ⟨L,⟨α⟩⟩
    exact ⟨Mappings.system (CostructuredArrow.mk α.hom)⟩
  rintro ⟨p⟩
  exact ⟨p.lift,⟨p.factor⟩⟩

theorem uniqueLift_iff (F : X ⟶ (roots m r).diagram) :
    UniqueLift F ↔ ∃! _ : System F, True := by
  constructor
  · rintro ⟨L,α,h⟩
    let A : Mappings F := CostructuredArrow.mk α.hom
    refine ⟨Mappings.system A,trivial,fun p _ => ?_⟩
    obtain ⟨β,e,_⟩ := h p.lift p.factor
    let u : Mappings.realize p ⟶ A := CostructuredArrow.homMk β.hom (congrArg Iso.hom e)
    exact (Mappings.system_realize p).symm.trans (Mappings.same u)
  rintro ⟨p,_,h⟩
  refine ⟨p.lift,p.factor,fun G γ => ?_⟩
  let A := Mappings.realize p
  let B : Mappings F := CostructuredArrow.mk γ.hom
  let E := Mappings.discrete F
  have e : E.functor.obj B = E.functor.obj A :=
    congrArg Discrete.mk ((h (Mappings.system B) trivial).trans (Mappings.system_realize p).symm)
  let k : B ≅ A := E.functor.preimageIso (eqToIso e)
  let β : G ≅ p.lift := (CostructuredArrow.proj _ _).mapIso k
  refine ⟨β,Iso.ext (CostructuredArrow.w k.hom),?_⟩
  intro v hv
  let u : B ⟶ A := CostructuredArrow.homMk v.hom (congrArg Iso.hom hv)
  exact Iso.ext (congrArg (fun z : B ⟶ A => z.left) (Mappings.ext u k.hom))

def fixedSystem (F : X ⟶ (roots m r).diagram) (D : Cut m)
    (h : ∀ {S : Site} (x : Test X S), Vanishes D (value F x)) : System F where
  point x := (chosen D _ ((vanishes_iff _ _).mp (h x))).point
  agree _ := rfl
  base _ f := (Components.pull_oneAt D f).symm

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
