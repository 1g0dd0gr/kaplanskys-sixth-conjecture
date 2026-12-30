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

public import LeanK6.Moduli.Stacks.Orbifolds.Prism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic

structure Resolution (A B : Type) [Groupoid.{0} A] [Groupoid.{0} B] where
  proj : A ⥤ B
  onto : Function.Surjective proj.obj
  [full : proj.Full]
  [faithful : proj.Faithful]

attribute [instance] Resolution.full Resolution.faithful

namespace Resolution

variable {A B : Type} [Groupoid.{0} A] [Groupoid.{0} B] (R : Resolution A B)

def choose (y : B) : A := (R.onto y).choose

theorem over (y : B) : R.proj.obj (R.choose y) = y := (R.onto y).choose_spec

def sectionMap : B ⥤ A where
  obj := R.choose
  map {x y} p := R.proj.preimage (eqToHom (R.over x) ≫ p ≫ eqToHom (R.over y).symm)
  map_id x := by
    apply R.proj.map_injective
    rw [R.proj.map_preimage,R.proj.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]
  map_comp p q := by
    apply R.proj.map_injective
    simp only [R.proj.map_preimage,R.proj.map_comp,Category.assoc,
      eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]

theorem map_section {x y : B} (p : x ⟶ y) :
    R.proj.map (R.sectionMap.map p) ≫ eqToHom (R.over y) = eqToHom (R.over x) ≫ p := by
  change R.proj.map (R.proj.preimage _) ≫ _ = _
  rw [R.proj.map_preimage,Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

def sectionIso : R.sectionMap ⋙ R.proj ⟶ 𝟭 B where
  app x := eqToHom (R.over x)
  naturality {_ _} p := R.map_section p

def liftIdentity (x : A) : R.sectionMap.obj (R.proj.obj x) ⟶ x :=
  R.proj.preimage (eqToHom (R.over _))

theorem proj_identity (x : A) : R.proj.map (R.liftIdentity x) = eqToHom (R.over (R.proj.obj x)) :=
  R.proj.map_preimage _

theorem lift_natural {x y : A} (p : x ⟶ y) :
    R.sectionMap.map (R.proj.map p) ≫ R.liftIdentity y = R.liftIdentity x ≫ p := by
  apply R.proj.map_injective
  rw [R.proj.map_comp,R.proj.map_comp,R.proj_identity,R.proj_identity]
  exact R.map_section _

variable (E : LocalSystem B)

theorem pull_semisimple (ss : E.Semisimple) : (E.pull R.proj).Semisimple :=
  fun x => (ss _).onto (f := R.proj.mapVertexGroup x) (fun u => R.proj.map_surjective u)

theorem restore_semisimple (ss : (E.pull R.proj).Semisimple) : E.Semisimple := by
  intro x
  obtain ⟨x,rfl⟩ := R.onto x
  intro W hW
  obtain ⟨U,c,hU⟩ := ss x W (fun g => hW (R.proj.map g))
  refine ⟨U,c,fun g => ?_⟩
  obtain ⟨g,rfl⟩ := R.proj.map_surjective g
  exact hU g

theorem splitH (c : E.H) :
    (E.forward R.sectionIso).pushH ((E.pull R.proj).pullH R.sectionMap (E.pullH R.proj c)) = c := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  exact E.prism_class R.sectionIso (E.classOf b)

theorem injectiveH : Function.Injective (E.pullH R.proj) := by
  intro c d e
  exact (R.splitH E c).symm.trans
    ((congrArg (fun u => (E.forward R.sectionIso).pushH
      ((E.pull R.proj).pullH R.sectionMap u)) e).trans (R.splitH E d))

theorem injectiveZ : Function.Injective (E.pullZ R.proj) := by
  intro b c h
  refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
  obtain ⟨x,rfl⟩ := R.onto x
  obtain ⟨y,rfl⟩ := R.onto y
  obtain ⟨p,rfl⟩ := R.proj.map_surjective p
  exact congrArg (fun a => a.val x y p) h

def descend : (E.pull R.proj).Z →ₗ[ℂ] E.Z :=
  (E.forward R.sectionIso).pushZ.comp ((E.pull R.proj).pullZ R.sectionMap)

theorem descend_class (b : (E.pull R.proj).Z) (c : E.H)
    (h : (E.pull R.proj).classOf b = E.pullH R.proj c) :
    E.classOf (R.descend E b) = c :=
  (congrArg (fun u => (E.forward R.sectionIso).pushH
    ((E.pull R.proj).pullH R.sectionMap u)) h).trans (R.splitH E c)

theorem recover (b : (E.pull R.proj).Z) (h : ∀ x, b.val _ _ (R.liftIdentity x) = 0) :
    E.pullZ R.proj (R.descend E b) = b := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
  have e := congrArg (b.val _ _) (R.lift_natural p)
  rw [b.property,b.property,h,h,map_zero,add_zero,zero_add] at e
  change _ = E.T (R.proj.map (R.liftIdentity x)) _ at e
  rw [R.proj_identity] at e
  exact (congrArg (E.parallel (eqToHom (R.over (R.proj.obj x)))) e).trans (E.parallel_T _ _)

end Resolution

end LeanK6.Divisibility.Orbifold
end
