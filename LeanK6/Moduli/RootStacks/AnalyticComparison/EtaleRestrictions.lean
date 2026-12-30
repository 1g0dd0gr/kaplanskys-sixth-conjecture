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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleDiagram

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

variable {A : Atlas} [A.Prestack] {ι : Type*} {X : ι → Site} {r : ∀ i, X i ⟶ S}

namespace Atlas
open Pseudofunctor

theorem compare_hom (x : Section A S) (f : T ⟶ S) (g : U ⟶ T) (q : U ⟶ S)
    (e : g ≫ f = q) :
    (A.diagram.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc (by subst q; rfl)).hom.toNatTrans.app x =
      (eqToHom (congrArg x.restrict e.symm) : x.restrict q ⟶ (x.restrict f).restrict g) := by
  subst q
  erw [A.diagram.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  rfl

theorem compare_inv (x : Section A S) (f : T ⟶ S) (g : U ⟶ T) (q : U ⟶ S)
    (e : g ≫ f = q) :
    (A.diagram.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc (by subst q; rfl)).inv.toNatTrans.app x =
      (eqToHom (congrArg x.restrict e) : (x.restrict f).restrict g ⟶ x.restrict q) := by
  subst q
  erw [A.diagram.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  rfl

namespace Descent
variable (D : A.Descent r)

def part (i : ι) : Section A (X i) := D.obj i

def trans (q : T ⟶ S) {i j : ι} (u : T ⟶ X i) (v : T ⟶ X j)
    (e : u ≫ r i = q) (h : v ≫ r j = q) :
    (part D i).restrict u ⟶ (part D j).restrict v :=
  D.hom q u v e h

theorem trans_id (q : T ⟶ S) {i : ι} (u : T ⟶ X i) (e : u ≫ r i = q) :
    trans D q u u e e = 𝟙 _ :=
  D.hom_self q u e

theorem trans_comp (q : T ⟶ S) {i j k : ι} (u : T ⟶ X i) (v : T ⟶ X j) (w : T ⟶ X k)
    (e : u ≫ r i = q) (h : v ≫ r j = q) (a : w ≫ r k = q) :
    trans D q u v e h ≫ trans D q v w h a = trans D q u w e a :=
  D.hom_comp q u v w e h a

theorem restrict_trans (q : T ⟶ S) {i j : ι} (u : T ⟶ X i) (v : T ⟶ X j)
    (e : u ≫ r i = q) (h : v ≫ r j = q) (g : U ⟶ T) :
    (trans D q u v e h).restrict g =
      trans D (g ≫ q) (g ≫ u) (g ≫ v)
        (congrArg (g ≫ ·) e) (congrArg (g ≫ ·) h) := by
  have b := D.pullHom_hom g q (g ≫ q) rfl u v e h (g ≫ u) (g ≫ v) rfl rfl
  unfold LocallyDiscreteOpToCat.pullHom at b
  erw [compare_hom (part D i) u g _ rfl,compare_inv (part D j) v g _ rfl,
    eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id] at b
  exact b

end Descent

abbrev canonical (r : ∀ i, X i ⟶ S) (x : Section A S) : A.Descent r :=
  (A.diagram.toDescentData r).obj x

theorem canonical_trans (x : Section A S) (q : T ⟶ S) {i j : ι} (u : T ⟶ X i) (v : T ⟶ X j)
    (e : u ≫ r i = q) (h : v ≫ r j = q) :
    Descent.trans (canonical r x) q u v e h = eqToHom (congrArg x.restrict (e.trans h.symm)) := by
  change (A.diagram.mapComp' (r i).op.toLoc u.op.toLoc q.op.toLoc (by subst q; rfl)).inv.toNatTrans.app x ≫
    (A.diagram.mapComp' (r j).op.toLoc v.op.toLoc q.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x = _
  erw [compare_inv x (r i) u q e,compare_hom x (r j) v q h,eqToHom_trans]

end Atlas

end LeanK6.Divisibility.RootComparison.Etale
end
