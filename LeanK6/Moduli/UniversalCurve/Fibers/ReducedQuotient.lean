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

public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedQuotientRing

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

namespace ClosedChange

theorem in_open {P Q U V L Z : Scheme.{0}}
    (a : U ⟶ P) [IsOpenImmersion a] (p : P ⟶ Q) (k : V ⟶ Q)
    {u : L ⟶ V} {q : L ⟶ P} {v : Z ⟶ V} {r : Z ⟶ U}
    (h : IsPullback u q k p) (l : IsPullback v r k (a ≫ p)) [AlgebraicGeometry.IsReduced L] :
    AlgebraicGeometry.IsReduced Z := by
  obtain ⟨j,b,c⟩ := h.exists_lift v (r ≫ a) (by rw [l.w,Category.assoc])
  have s : IsPullback j r q a := by
    refine IsPullback.of_right ?_ c h
    rw [b]
    exact l
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) s.flip inferInstance
  exact isReduced_of_isOpenImmersion j

theorem open_pull {Q U Z : Scheme.{0}} {m : ℕ} (hm : 2 ≤ m) (x : B ⟶ M m)
    (a : U ⟶ (Pull.curve hm x).left) [IsOpenImmersion a]
    (k : Q ⟶ B.left) {v : Z ⟶ Q} {r : Z ⟶ U}
    (l : IsPullback v r k (a ≫ (Pull.π hm x).left)) [AlgebraicGeometry.IsReduced Q] :
    AlgebraicGeometry.IsReduced Z := by
  let V : SchemeOver := Over.mk (k ≫ B.hom)
  let t : V ⟶ B := Over.homMk k
  have : AlgebraicGeometry.IsReduced V.left := ‹AlgebraicGeometry.IsReduced Q›
  have : AlgebraicGeometry.IsReduced (Pull.curve hm (t ≫ x)).left :=
    reduced_total hm (t ≫ x) (Pull.total hm (t ≫ x)) (IsPullback.of_hasPullback _ _)
  have h : IsPullback (Pull.π hm (t ≫ x)).left (Pull.change hm x t).left k
      (Pull.π hm x).left := (Pull.pullback_change hm x t).map (Over.forget _)
  exact in_open a _ k h l

theorem quotient_reduced {R S : CommRingCat} (g : R ⟶ S) (I : Ideal R)
    (h : ∀ {Z : Scheme.{0}} {v : Z ⟶ Spec (CommRingCat.of (R ⧸ I))} {r : Z ⟶ Spec S},
      IsPullback v r (Spec.map (quo I)) (Spec.map g) → AlgebraicGeometry.IsReduced Z) :
    _root_.IsReduced (S ⧸ I.map g.hom) := by
  have q := h (isPullback_SpecMap_of_isPushout _ _ _ _ (pushout I g))
  exact (affine_isReduced_iff (CommRingCat.of (S ⧸ I.map g.hom))).mp q

theorem quotient_pull {X : Site} {S : CommRingCat} {m : ℕ} (hm : 2 ≤ m)
    (x : space X ⟶ M m) (a : Spec S ⟶ (Pull.curve hm x).left) [IsOpenImmersion a]
    (g : CommRingCat.of X.unop ⟶ S) (b : a ≫ (Pull.π hm x).left = Spec.map g)
    (I : Ideal X.unop) [I.IsPrime] : _root_.IsReduced (S ⧸ I.map g.hom) := by
  have : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (X.unop ⧸ I))) :=
    (affine_isReduced_iff _).mpr inferInstance
  apply quotient_reduced g I
  intro Z v r h
  rw [← b] at h
  exact open_pull hm x a _ h

end ClosedChange

theorem reduced_quotient {T : Site} {m : ℕ} (hm : 2 ≤ m) (d : Data m X.unop)
    (a : space T ⟶ FamilyOf.curve hm d) [IsOpenImmersion a.left] (f : T ⟶ X)
    (hf : a ≫ FamilyOf.π hm d = send f) (I : Ideal X.unop) [I.IsPrime] :
    _root_.IsReduced (T.unop ⧸ I.map f.unop.hom.toRingHom) :=
  ClosedChange.quotient_pull (X:=X) (S:=CommRingCat.of T.unop) hm (FamilyOf.base hm d)
    a.left (CommRingCat.ofHom f.unop.hom.toRingHom)
    (congrArg (fun k : space T ⟶ space X => k.left) hf) I

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
