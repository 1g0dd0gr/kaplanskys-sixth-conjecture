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

public import LeanK6.Moduli.NormalizedBoundary.Groupoid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U : Site}

open Pseudofunctor
variable {ι : Type*} {V : ι → Site} {f : ∀ i, V i ⟶ S}

abbrev Descent (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : ∀ i, V i ⟶ S) :=
  (diagram m r).DescentData f

theorem compare_hom (X : Object m r S) (a : T ⟶ S) (b : U ⟶ T) (q : U ⟶ S)
    (e : b ≫ a = q) :
    ((diagram m r).mapComp' a.op.toLoc b.op.toLoc q.op.toLoc (by subst q; rfl)).hom.toNatTrans.app X =
      (eqToHom (congrArg X.restrict e.symm) : X.restrict q ⟶ (X.restrict a).restrict b) := by
  subst q
  erw [(diagram m r).mapComp'_eq_mapComp a.op.toLoc b.op.toLoc]
  rfl

theorem compare_inv (X : Object m r S) (a : T ⟶ S) (b : U ⟶ T) (q : U ⟶ S)
    (e : b ≫ a = q) :
    ((diagram m r).mapComp' a.op.toLoc b.op.toLoc q.op.toLoc (by subst q; rfl)).inv.toNatTrans.app X =
      (eqToHom (congrArg X.restrict e) : (X.restrict a).restrict b ⟶ X.restrict q) := by
  subst q
  erw [(diagram m r).mapComp'_eq_mapComp a.op.toLoc b.op.toLoc]
  rfl

namespace Descent
variable (D : Descent m r f)

def part (i : ι) : Object m r (V i) := D.obj i

def transition (q : T ⟶ S) {i j : ι} (a : T ⟶ V i) (b : T ⟶ V j)
    (e : a ≫ f i = q) (h : b ≫ f j = q) :
    (part D i).restrict a ⟶ (part D j).restrict b :=
  D.hom q a b e h

theorem natural (q : T ⟶ S) {i j : ι} (a : T ⟶ V i) (b : T ⟶ V j)
    (e : a ≫ f i = q) (h : b ≫ f j = q) (g : U ⟶ T) :
    (Object.pull m r g).map (transition D q a b e h) =
      transition D (g ≫ q) (g ≫ a) (g ≫ b) (congrArg (g ≫ ·) e) (congrArg (g ≫ ·) h) := by
  have k := D.pullHom_hom g q (g ≫ q) rfl a b e h (g ≫ a) (g ≫ b) rfl rfl
  unfold LocallyDiscreteOpToCat.pullHom at k
  erw [compare_hom (part D i) a g _ rfl,compare_inv (part D j) b g _ rfl,
    eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id] at k
  exact k

def underlying : (roots m r).Descent f where
  obj i := (part D i).obj
  hom _ q _ _ a b e h := (transition D q a b e h).map
  pullHom_hom _ _ g q q' hq i j a b e h ga gb ea eb := by
    subst q' ga gb
    unfold LocallyDiscreteOpToCat.pullHom
    erw [Atlas.compare_hom (part D i).obj a g _ rfl,Atlas.compare_inv (part D j).obj b g _ rfl,
      eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact congrArg Object.Hom.map (natural D q a b e h g)
  hom_self _ q i a e := congrArg Object.Hom.map (D.hom_self q (i:=i) a e)
  hom_comp _ q i j k a b c e h l := congrArg Object.Hom.map (D.hom_comp q a b c e h l)

end Descent

abbrev canonical (f : ∀ i, V i ⟶ S) (X : Object m r S) : Descent m r f :=
  ((diagram m r).toDescentData f).obj X

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
