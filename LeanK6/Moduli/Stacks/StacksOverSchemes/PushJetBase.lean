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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Deformation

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

namespace PairMap

variable (F : PairMap X Y Z)

def pushDeformation (u : Deformation x) (v : Deformation d) :
    Deformation ((F.map ℂ).obj (x,d)) where
  obj := (F.map (DualNumber ℂ)).obj (u.obj,v.obj)
  base := (F.base π).app (u.obj,v.obj) ≫ (F.map ℂ).map (u.base ×ₘ v.base)

theorem pushDeformation_congr (u : Deformation x) (v : Deformation d)
    (u' : Deformation x) (v' : Deformation d)
    (hu : (Deformation.relation x).r u u') (hv : (Deformation.relation d).r v v') :
    (F.pushDeformation u v).classOf = (F.pushDeformation u' v').classOf := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  refine (Deformation.eq_iff _ _).mpr ⟨(F.map (DualNumber ℂ)).map (s ×ₘ t),?_⟩
  have h := (F.base π).naturality (s ×ₘ t)
  simp only [Functor.comp_map] at h
  change (Z.pull π).map ((F.map (DualNumber ℂ)).map (s ×ₘ t)) ≫
      (F.base π).app (u'.obj,v'.obj) ≫ (F.map ℂ).map (u'.base ×ₘ v'.base) =
    (F.base π).app (u.obj,v.obj) ≫ (F.map ℂ).map (u.base ×ₘ v.base)
  rw [← Category.assoc,h,Category.assoc,← Functor.map_comp]
  rw [← hs,← ht]
  rfl

def pushJet (u : Deformation.Classes x) (v : Deformation.Classes d) :
    Deformation.Classes ((F.map ℂ).obj (x,d)) :=
  Quotient.liftOn₂ u v (fun a b => (F.pushDeformation a b).classOf) F.pushDeformation_congr

theorem pushJet_classOf (u : Deformation x) (v : Deformation d) :
    F.pushJet u.classOf v.classOf = (F.pushDeformation u v).classOf := rfl

end PairMap

namespace Deformation

abbrev inclusion : ℂ →ₐ[ℂ] DualNumber ℂ := Algebra.ofId ℂ (DualNumber ℂ)

def constant (x : X.fiber ℂ) : Deformation x where
  obj := (X.pull inclusion).obj x
  base := inv ((X.chain inclusion π).app x) ≫ (X.unit ℂ).app x

def zero (x : X.fiber ℂ) : Classes x := (constant x).classOf

end Deformation

def Infinitesimal.zero (p : S.C) : Infinitesimal p :=
  ⟨push Deformation.inclusion p,rfl⟩

def Family.deform (a : Family X S) {p : S.C} (e : a.obj p ⟶ x) (z : Infinitesimal p) :
    Deformation.Classes x :=
  Deformation.classOf (X := X) ⟨a.obj z.val,a.along π z.val p z.property ≫ e⟩

open Deformation in
theorem Family.deform_zero (a : Family X S) {p : S.C} (e : a.obj p ⟶ x) :
    a.deform e (Infinitesimal.zero p) = Deformation.zero x := by
  refine (Deformation.eq_iff _ _).mpr ⟨inv (a.base inclusion p) ≫ (X.pull inclusion).map e,?_⟩
  change (X.pull π).map (inv (a.base inclusion p) ≫ (X.pull inclusion).map e) ≫
      inv ((X.chain inclusion π).app x) ≫ (X.unit ℂ).app x =
    a.along π (push inclusion p) _ rfl ≫ e
  rw [Family.along_refl,Functor.map_comp,Functor.map_inv,Category.assoc]
  apply (cancel_epi ((X.pull π).map (a.base inclusion p))).mp
  rw [IsIso.hom_inv_id_assoc]
  apply (cancel_epi ((X.chain inclusion π).app (a.obj p))).mp
  have nat := (X.chain inclusion π).naturality e
  simp only [Functor.comp_map] at nat
  rw [← Category.assoc,← nat,Category.assoc,IsIso.hom_inv_id_assoc]
  rw [← Category.assoc ((X.pull π).map (a.base inclusion p)),← Category.assoc,← a.chain]
  change (X.pull (AlgHom.id ℂ ℂ)).map e ≫ (X.unit ℂ).app x = a.base (AlgHom.id ℂ ℂ) p ≫ e
  rw [a.unit]
  exact (X.unit ℂ).naturality e

theorem Chart.deform_zero (a : Chart A X) {p : A.U.C} (e : a.atlas.obj p ⟶ x) :
    a.deform e ⟨push Deformation.inclusion p,rfl⟩ = Deformation.zero x :=
  a.atlas.deform_zero e

end LeanK6.Divisibility.Algebraic.Fibered
end
