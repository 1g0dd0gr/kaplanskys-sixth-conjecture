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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ComplexOrb
public import LeanK6.Moduli.Stacks.Orbifolds.ClassEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v

namespace Stack
open Orbifold
open scoped CategoryTheory.Prod Classical

variable {A D Z : Stack.{u,v}} (f : Map A D Z)

def restrictionMate (d : D.points) :
    slice f (D.asVertex.obj d) ⋙ Z.complexEquivalence.inverse ⟶
      A.complexEquivalence.inverse ⋙ complexSlice f d :=
  CategoryTheory.Functor.whiskerRight A.complexEquivalence.counitIso.inv
      (slice f (D.asVertex.obj d) ⋙ Z.complexEquivalence.inverse) ≫
    CategoryTheory.Functor.whiskerLeft A.complexEquivalence.inverse
      (CategoryTheory.Functor.whiskerRight (complexComparison f d).hom Z.complexEquivalence.inverse) ≫
    CategoryTheory.Functor.whiskerLeft (A.complexEquivalence.inverse ⋙ complexSlice f d)
      Z.complexEquivalence.unitIso.inv

theorem restrictionMate_app (d : D.points) (x : A.ComplexOrb) :
    (restrictionMate f d).app (A.toOrb.obj x) =
      Z.complexEquivalence.inverse.map ((complexComparison f d).hom.app x) ≫
        Z.complexEquivalence.unitIso.inv.app ((complexSlice f d).obj x) ≫
        (complexSlice f d).map (A.complexEquivalence.unitIso.hom.app x) := by
  let F := slice f (D.asVertex.obj d)
  let G := complexSlice f d
  let p : x ⟶ A.complexEquivalence.inverse.obj (A.toOrb.obj x) :=
    A.complexEquivalence.unitIso.hom.app x
  have h : A.complexEquivalence.counitIso.inv.app (A.toOrb.obj x) = A.toOrb.map p := by
    apply (cancel_mono (A.complexEquivalence.counitIso.hom.app (A.toOrb.obj x))).mp
    exact (A.complexEquivalence.counitIso.inv_hom_id_app _).trans
      (A.complexEquivalence.functor_unitIso_comp x).symm
  have n : F.map (A.toOrb.map p) ≫ (complexComparison f d).hom.app _ =
      (complexComparison f d).hom.app x ≫ Z.toOrb.map (G.map p) :=
    (complexComparison f d).hom.naturality p
  have m : Z.complexEquivalence.inverse.map (Z.toOrb.map (G.map p)) ≫
      Z.complexEquivalence.unitIso.inv.app _ =
      Z.complexEquivalence.unitIso.inv.app (G.obj x) ≫ G.map p :=
    Z.complexEquivalence.unitIso.inv.naturality (G.map p)
  simp only [restrictionMate,NatTrans.comp_app,CategoryTheory.Functor.whiskerRight_app,
    CategoryTheory.Functor.whiskerLeft_app,CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.comp_map]
  erw [h,← Category.assoc,← Z.complexEquivalence.inverse.map_comp,n,
    Z.complexEquivalence.inverse.map_comp,Category.assoc,m]

variable (L : LocalSystem Z.ComplexOrb) (d : D.points)

def restrictionChange :
    ((Z.toAtlas L).pull (slice f (D.asVertex.obj d))).Flat
      (A.toAtlas (L.pull (complexSlice f d))) :=
  L.forward (restrictionMate f d)

def restrictionChangeInverse :
    (A.toAtlas (L.pull (complexSlice f d))).Flat
      ((Z.toAtlas L).pull (slice f (D.asVertex.obj d))) :=
  L.backward (restrictionMate f d)

theorem restrictionChange_iso :
    let P := restrictionChange f L d
    let Q := restrictionChangeInverse f L d
    (∀ x v, Q.app x (P.app x v) = v) ∧ (∀ x v, P.app x (Q.app x v) = v) :=
  ⟨L.backward_forward (restrictionMate f d),L.forward_backward (restrictionMate f d)⟩

theorem restrictionChange_class (a : L.H) :
    (restrictionChange f L d).pushH
      ((Z.toAtlas L).pullH (slice f (D.asVertex.obj d))
        (L.pullH Z.complexEquivalence.inverse a)) =
    (L.pull (complexSlice f d)).pullH A.complexEquivalence.inverse
      (L.pullH (complexSlice f d) a) := by
  obtain ⟨b,rfl⟩ := L.class_surjective a
  exact L.prism_class (restrictionMate f d) (L.classOf b)

theorem restrictionChange_classEquivalence (a : L.H) :
    (restrictionChange f L d).pushH
      ((Z.toAtlas L).pullH (slice f (D.asVertex.obj d))
        (L.classEquivalence Z.complexEquivalence.symm a)) =
    (L.pull (complexSlice f d)).classEquivalence A.complexEquivalence.symm
      (L.pullH (complexSlice f d) a) :=
  restrictionChange_class f L d a

theorem restrictionChange_app (x : A.ComplexOrb)
    (v : (Z.toAtlas L).fiber ((slice f (D.asVertex.obj d)).obj (A.toOrb.obj x))) :
    (A.fromAtlas (L.pull (complexSlice f d))).app x
        ((restrictionChange f L d).app (A.toOrb.obj x) v) =
      (Z.fromAtlas L).app ((complexSlice f d).obj x)
        (((Z.toAtlas L).forward (complexComparison f d).hom).app x v) := by
  let G := complexSlice f d
  let t := (complexComparison f d).hom.app x
  have k : (Z.toAtlas L).parallel t v = L.parallel (Z.complexEquivalence.inverse.map t) v := by
    apply (L.parallel (Z.complexEquivalence.inverse.map t)).symm.injective
    exact ((Z.toAtlas L).T_parallel t v).trans (L.T_parallel _ v).symm
  have r : Groupoid.inv (Z.complexEquivalence.unitIso.inv.app (G.obj x)) =
      Z.complexEquivalence.unitIso.hom.app (G.obj x) :=
    (Groupoid.inv_eq_inv _).trans
      (IsIso.eq_inv_of_hom_inv_id (Z.complexEquivalence.unitIso.inv_hom_id_app _)).symm
  change L.T (G.map (A.complexEquivalence.unitIso.hom.app x))
      (L.parallel ((restrictionMate f d).app (A.toOrb.obj x)) v) =
    L.T (Z.complexEquivalence.unitIso.hom.app (G.obj x)) ((Z.toAtlas L).parallel t v)
  erw [restrictionMate_app,L.parallel_comp,L.parallel_comp,L.T_parallel,k]
  exact congrArg (fun p => L.T p (L.parallel (Z.complexEquivalence.inverse.map t) v)) r

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
