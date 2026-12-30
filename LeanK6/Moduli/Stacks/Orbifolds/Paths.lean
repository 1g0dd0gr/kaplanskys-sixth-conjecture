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

public import LeanK6.ColoredSpheres.Cabling.Harmonic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup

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

structure LocalSystem (A : Type u) [Groupoid.{v} A] where
  fiber : A → Type
  [add : ∀ x, AddCommGroup (fiber x)]
  [module : ∀ x, Module ℂ (fiber x)]
  [finite : ∀ x, FiniteDimensional ℂ (fiber x)]
  T : ∀ {x y : A}, (x ⟶ y) → (fiber y →ₗ[ℂ] fiber x)
  id : ∀ x z, T (𝟙 x) z = z
  comp : ∀ {x y t : A} (p : x ⟶ y) (q : y ⟶ t) v, T (p ≫ q) v = T p (T q v)

attribute [instance] LocalSystem.add LocalSystem.module LocalSystem.finite

variable {A : Type u} [Groupoid.{v} A] {B : Type w} [Groupoid.{z} B]

namespace LocalSystem

variable (E : LocalSystem A)

def parallel {x y : A} (p : x ⟶ y) : E.fiber x ≃ₗ[ℂ] E.fiber y where
  __ := E.T (Groupoid.inv p)
  invFun := E.T p
  left_inv t := by
    change E.T p (E.T (Groupoid.inv p) t) = t
    rw [← E.comp, Groupoid.comp_inv, E.id]
  right_inv t := by
    change E.T (Groupoid.inv p) (E.T p t) = t
    rw [← E.comp, Groupoid.inv_comp, E.id]

theorem parallel_T {x y : A} (p : x ⟶ y) (t : E.fiber y) : E.parallel p (E.T p t) = t :=
  (E.parallel p).apply_symm_apply t

theorem T_parallel {x y : A} (p : x ⟶ y) (t : E.fiber x) : E.T p (E.parallel p t) = t :=
  (E.parallel p).symm_apply_apply t

theorem parallel_comp {x y t : A} (p : x ⟶ y) (q : y ⟶ t) (a : E.fiber x) :
    E.parallel (p ≫ q) a = E.parallel q (E.parallel p a) := by
  apply (E.parallel (p ≫ q)).symm.injective
  change E.T (p ≫ q) _ = E.T (p ≫ q) _
  rw [E.T_parallel,E.comp,E.T_parallel,E.T_parallel]

def monodromy (x : A) : (x ⟶ x) →* Module.End ℂ (E.fiber x) where
  toFun p := E.T p
  map_one' := LinearMap.ext (E.id x)
  map_mul' p q := LinearMap.ext (E.comp p q)

def Semisimple : Prop := ∀ x, Harmonic.Semisimple (E.monodromy x)

def Z : Submodule ℂ (∀ x y : A, (x ⟶ y) → E.fiber x) where
  carrier := {b | ∀ x y t (p : x ⟶ y) (q : y ⟶ t),
    b x t (p ≫ q) = b x y p + E.T p (b y t q)}
  zero_mem' := by intro x y t p q; simp
  add_mem' := by
    intro a b ha hb x y t p q
    simp only [Pi.add_apply,ha x y t p q,hb x y t p q,map_add]
    abel
  smul_mem' := by
    intro r b hb x y t p q
    simp only [Pi.smul_apply,hb x y t p q,map_smul,smul_add]

def delta : (∀ x, E.fiber x) →ₗ[ℂ] E.Z where
  toFun f := ⟨fun x y p => f x - E.T p (f y),fun x y t p q => by
    dsimp only
    rw [E.comp,map_sub]; abel⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
    change f x + g x - E.T p (f y + g y) = (f x - E.T p (f y)) + (g x - E.T p (g y))
    rw [map_add]; abel
  map_smul' r f := by
    refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
    change r • f x - E.T p (r • f y) = r • (f x - E.T p (f y))
    rw [map_smul,smul_sub]

abbrev H := E.Z ⧸ LinearMap.range E.delta

def classOf : E.Z →ₗ[ℂ] E.H := (LinearMap.range E.delta).mkQ

theorem class_surjective : Function.Surjective E.classOf :=
  Submodule.Quotient.mk_surjective _

def pull (F : B ⥤ A) : LocalSystem B where
  fiber x := E.fiber (F.obj x)
  T p := E.T (F.map p)
  id x a := by rw [F.map_id,E.id]
  comp p q a := by rw [F.map_comp,E.comp]

def pullZ (F : B ⥤ A) : E.Z →ₗ[ℂ] (E.pull F).Z where
  toFun b := ⟨fun x y p => b.val (F.obj x) (F.obj y) (F.map p),fun x y t p q => by
    dsimp only
    rw [F.map_comp]; exact b.property _ _ _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullH (F : B ⥤ A) : E.H →ₗ[ℂ] (E.pull F).H :=
  Submodule.mapQ _ _ (E.pullZ F) (by
    rintro _ ⟨f,rfl⟩
    exact ⟨fun x => f (F.obj x),rfl⟩)

def loopZ (x : A) : E.Z →ₗ[ℂ] Cochain.Z (E.monodromy x) where
  toFun b := ⟨b.val x x,fun p q => b.property x x x p q⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def loopH (x : A) : E.H →ₗ[ℂ] Cochain.H1 (E.monodromy x) :=
  Submodule.mapQ _ _ (E.loopZ x) (by
    rintro _ ⟨f,rfl⟩
    exact ⟨f x,rfl⟩)

theorem loop_pull (F : B ⥤ A) (x : B) (c : E.H) :
    (E.pull F).loopH x (E.pullH F c) =
    Cochain.restrict (E.monodromy (F.obj x)) (F.mapVertexGroup x) (E.loopH (F.obj x) c) := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  rfl

structure Flat (L : LocalSystem A) where
  app : ∀ x, E.fiber x →ₗ[ℂ] L.fiber x
  natural : ∀ {x y : A} (p : x ⟶ y) t, app x (E.T p t) = L.T p (app y t)

namespace Flat

variable {E L : LocalSystem A} (P : E.Flat L)

def pushZ : E.Z →ₗ[ℂ] L.Z where
  toFun b := ⟨fun x y p => P.app x (b.val x y p),fun x y t p q => by
    dsimp only
    rw [b.property x y t p q,map_add,P.natural]⟩
  map_add' a b := Subtype.ext (funext fun x => funext fun y => funext fun p =>
    map_add (P.app x) (a.val x y p) (b.val x y p))
  map_smul' r b := Subtype.ext (funext fun x => funext fun y => funext fun p =>
    map_smul (P.app x) r (b.val x y p))

def pushH : E.H →ₗ[ℂ] L.H :=
  Submodule.mapQ _ _ P.pushZ (by
    rintro _ ⟨f,rfl⟩
    refine ⟨fun x => P.app x (f x),Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)⟩
    change P.app x (f x) - L.T p (P.app y (f y)) = P.app x (f x - E.T p (f y))
    rw [map_sub,P.natural])

theorem loop_push (x : A) (c : E.H) :
    L.loopH x (P.pushH c) =
    Canonical.mapH (E.monodromy x) (L.monodromy x) (P.app x)
      (fun p t => P.natural p t) (E.loopH x c) := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  rfl

end Flat

end LocalSystem

end LeanK6.Divisibility.Orbifold
end
