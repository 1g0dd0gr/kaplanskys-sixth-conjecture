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

public import LeanK6.Moduli.NormalizedBoundary.UniversalCompareLift
public import LeanK6.Moduli.NormalizedBoundary.UniversalModel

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

theorem System.on_chart (p : System (forget m r)) (Z : Object m r S)
    (P : Presentation Z.obj) {D : Cut m} (e : Z.components = Components.oneAt S.unop D) :
    (p.point (S:=S) Z).val = Z.components := by
  let i := P.chart.index
  let B := Model.base r i D
  let A : Object m r B := chosen D (Model.obj r i D)
    ((vanishes_iff _ _).mp (Model.vanishing r i D))
  obtain ⟨f,⟨u⟩⟩ := Model.factor P ((vanishes_iff D Z.obj).mpr (Z.onCut e))
  let k : A.restrict f ⟶ Z := ⟨u,(Components.pull_oneAt D f).trans e.symm⟩
  have v : (p.point (S:=B) A).val = A.components :=
    Model.forced r i D (𝟙 B) (RingHom.Flat.id _) (p.point (S:=B) A)
  refine (p.agree (S:=S) (x:=A.restrict f) (y:=Z) k).symm.trans ?_
  exact (p.base (S:=B) A f).trans ((congrArg (·.pull f) v).trans k.agree)

theorem System.on_boundary (p : System (forget m r)) (Z : Object m r S) :
    (p.point (S:=S) Z).val = Z.components := by
  refine Components.unique (etaleTopology.intersection_covering Z.obj.cover
    Z.components.covering) _ _ ?_
  rintro T f ⟨a,D,e⟩
  exact (p.base (S:=S) Z f).symm.trans (p.on_chart (Z.restrict f) (presentationAt Z.obj f a) e)

theorem forget_unique (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : UniqueLift (forget m r) := by
  apply (uniqueLift_iff _).mpr
  let p : System (forget m r) :=
    { point x := x.point
      agree u := u.agree
      base _ _ := rfl }
  refine ⟨p,trivial,fun q _ => System.ext ?_⟩
  exact fun {S} Z => q.on_boundary (S:=S) Z

def unitIso (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    𝟙 (diagram m r) ≫ forget m r ≅ forget m r :=
  λ_ (show diagram m r ⟶ (roots m r).diagram from forget m r)

theorem endomorphism {L : (stack m r).F ⟶ (stack m r).F}
    (a : L ≫ forget m r ≅ forget m r) :
    ∃! β : L ≅ 𝟙 (stack m r).F,
      whiskerRightIso β (forget m r) ≪≫ (unitIso m r) = a :=
  (forget_unique m r).compare a (unitIso m r)

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
