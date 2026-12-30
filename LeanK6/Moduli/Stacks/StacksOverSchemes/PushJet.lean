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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.PushJetBase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine Formal
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

variable {X Y Z : Space.{u,v}} {x : X.fiber ℂ} {d : Y.fiber ℂ}
    {A D B : Presentation} {S T U W : Affine}

theorem Infinitesimal.velocity_zero (p : S.C) :
    velocity (Infinitesimal.zero p).val = 0 := rfl

theorem Infinitesimal.eq_zero_iff {p : S.C} (u : Infinitesimal p) :
    u = Infinitesimal.zero p ↔ velocity u.val = 0 := by
  refine ⟨fun h => h ▸ Infinitesimal.velocity_zero p,fun h => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext j
  exact TrivSqZeroExt.ext (congrArg (fun q : S.C => q.val j) u.property) (congrFun h j)

theorem Chart.deform_eq_zero_iff (a : Chart A X) {p : A.U.C} (e : a.atlas.obj p ⟶ x)
    (u : Infinitesimal p) :
    a.deform e u = Deformation.zero x ↔ velocity u.val = 0 := by
  rw [← a.deform_zero e,(a.deform_injective e).eq_iff]
  exact u.eq_zero_iff

def Infinitesimal.pair {p : S.C} {q : T.C} (u : Infinitesimal p) (v : Infinitesimal q) :
    Infinitesimal (Affine.pair p q) :=
  ⟨Affine.pair u.val v.val,by rw [push_pair,u.property,v.property]⟩

theorem Lift.deform {a : Family X U} {b : Family X S} {l : Regular W S} {z : Regular W U}
    (i : Lift a b l z) {p : S.C} (e : b.obj p ⟶ x) (u : Infinitesimal p)
    (w : W.Pt (DualNumber ℂ)) (hw : l.app w = u.val) (t : W.C) (ht : Affine.push π w = t)
    (hp : l.map t = p) :
    b.deform e u = a.deform (i.app t ≫ eqToHom (congrArg b.obj hp) ≫ e)
      ⟨z.app w,(z.push_app π w).trans (congrArg z.map ht)⟩ := by
  subst t
  subst p
  rcases u with ⟨u,hu⟩
  dsimp only at hw
  subst u
  symm
  refine (Deformation.eq_iff _ _).mpr ⟨i.app w,?_⟩
  change (X.pull π).map (i.app w) ≫ b.along π _ _ (l.push_app π w) ≫ e =
    a.along π _ _ (z.push_app π w) ≫ i.app (Affine.push π w) ≫ eqToHom rfl ≫ e
  rw [← Category.assoc,i.natural,Category.assoc,eqToHom_refl,Category.id_comp]

namespace PairMap

variable (F : PairMap X Y Z)

open Deformation in
theorem pushJet_zero (x : X.fiber ℂ) (d : Y.fiber ℂ) :
    F.pushJet (Deformation.zero x) (Deformation.zero d) =
      Deformation.zero ((F.map ℂ).obj (x,d)) := by
  symm
  refine (Deformation.eq_iff _ _).mpr ⟨(F.base inclusion).app (x,d),?_⟩
  change (Z.pull π).map ((F.base inclusion).app (x,d)) ≫
      (F.base π).app (((X.pull inclusion).prod (Y.pull inclusion)).obj (x,d)) ≫
      (F.map ℂ).map ((inv ((X.chain inclusion π).app x) ≫ (X.unit ℂ).app x) ×ₘ
        (inv ((Y.chain inclusion π).app d) ≫ (Y.unit ℂ).app d)) =
    inv ((Z.chain inclusion π).app ((F.map ℂ).obj (x,d))) ≫
      (Z.unit ℂ).app ((F.map ℂ).obj (x,d))
  apply (cancel_epi ((Z.chain inclusion π).app ((F.map ℂ).obj (x,d)))).mp
  rw [IsIso.hom_inv_id_assoc,← Category.assoc ((Z.pull π).map _),← Category.assoc,
    ← F.chain,Category.assoc,← Functor.map_comp]
  let s := (X.chain inclusion π).app x
  let t := (Y.chain inclusion π).app d
  change (F.base (AlgHom.id ℂ ℂ)).app (x,d) ≫
      (F.map ℂ).map ((s ≫ inv s ≫ (X.unit ℂ).app x) ×ₘ
        (t ≫ inv t ≫ (Y.unit ℂ).app d)) = _
  rw [IsIso.hom_inv_id_assoc,IsIso.hom_inv_id_assoc]
  exact F.unit _

theorem pushJet_pair (a : Family X S) (b : Family Y T) {p : S.C} {q : T.C}
    (e : a.obj p ⟶ x) (f : b.obj q ⟶ d) (u : Infinitesimal p) (v : Infinitesimal q) :
    F.pushJet (a.deform e u) (b.deform f v) =
      (F.pair a b).deform ((F.map ℂ).map (e ×ₘ f)) (Infinitesimal.pair u v) := by
  refine (Deformation.eq_iff _ _).mpr ⟨𝟙 _,?_⟩
  change (Z.pull π).map (𝟙 ((F.map (DualNumber ℂ)).obj (a.obj u.val,b.obj v.val))) ≫
      (F.pair a b).along π _ _ (Infinitesimal.pair u v).property ≫ (F.map ℂ).map (e ×ₘ f) =
    (F.base π).app (a.obj u.val,b.obj v.val) ≫
      (F.map ℂ).map ((a.along π _ _ u.property ≫ e) ×ₘ (b.along π _ _ v.property ≫ f))
  rw [(Z.pull π).map_id,Category.id_comp,F.pair_along,Category.assoc,← Functor.map_comp]
  rfl

theorem pushJet_deform (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
    {p : A.U.C} {q : D.U.C} (u : Infinitesimal p) (v : Infinitesimal q)
    (e : a.atlas.obj p ⟶ x) (f : b.atlas.obj q ⟶ d)
    (w : R.W.Pt (DualNumber ℂ)) (hw : R.p.app w = Affine.pair u.val v.val)
    (t : R.W.C) (ht : Affine.push π w = t) (hp : R.p.map t = Affine.pair p q) :
    F.pushJet (a.deform e u) (b.deform f v) =
      c.deform (R.iso.app t ≫ eqToHom (congrArg (F.pair a.atlas b.atlas).obj hp) ≫
        (F.map ℂ).map (e ×ₘ f)) ⟨R.z.app w,(R.z.push_app π w).trans (congrArg R.z.map ht)⟩ :=
  (F.pushJet_pair a.atlas b.atlas e f u v).trans
    (R.iso.deform ((F.map ℂ).map (e ×ₘ f)) (Infinitesimal.pair u v) w hw t ht hp)

end PairMap

end LeanK6.Divisibility.Algebraic.Fibered
end
