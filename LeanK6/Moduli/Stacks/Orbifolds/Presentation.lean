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

public import LeanK6.Moduli.Stacks.Orbifolds.Loops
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

structure Point (A : Cover) where
  lift : A.space

namespace Point

variable {A B D : Cover}

instance (A : Cover) : Groupoid.{0} (Point A) where
  Hom _ _ := A.group
  id _ := 1
  comp g k := g * k
  inv g := g⁻¹
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc
  inv_comp := inv_mul_cancel
  comp_inv := mul_inv_cancel

def edge (x y : Point A) (g : A.group) : x ⟶ y := g

def label {x y : Point A} (p : x ⟶ y) : A.group := p

def finish {x y : Point A} (p : x ⟶ y) : A.space := label p • y.lift

theorem finish_comp {x y z : Point A} (p : x ⟶ y) (q : y ⟶ z) :
    finish (p ≫ q) = label p • finish q := mul_smul (label p) (label q) z.lift

def labels (x y : Point A) : (x ⟶ y) ≃ A.group where
  toFun := label
  invFun := edge x y
  left_inv _ := rfl
  right_inv _ := rfl

def atVertex (x : Point A) : A.group ≃* (x ⟶ x) where
  __ := (labels x x).symm
  map_mul' _ _ := rfl

def map (f : Cover.Map A B) : Point A ⥤ Point B where
  obj x := ⟨f.map x.lift⟩
  map p := f.hom (label p)
  map_id _ := map_one f.hom
  map_comp p q := map_mul f.hom (label p) (label q)

theorem finish_map (f : Cover.Map A B) {x y : Point A} (p : x ⟶ y) :
    finish ((map f).map p) = f.map (finish p) := (f.equiv (label p) y.lift).symm

def product (A D : Cover) : Point A × Point D ⥤ Point (A.prod D) where
  obj x := ⟨x.1.lift,x.2.lift⟩
  map p := (label p.1,label p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def family (f : Cover.Map (A.prod D) B) : Point A × Point D ⥤ Point B := product A D ⋙ map f

variable (E : LocalSystem (Point A))

def rho (x : Point A) : A.group →* Module.End ℂ (E.fiber x) :=
  (E.monodromy x).comp (atVertex x).toMonoidHom

theorem split (h : E.Semisimple) (x : Point A) : Semisimple (rho E x) :=
  (h x).onto (atVertex x).surjective

def restrict (x : Point A) : E.H →ₗ[ℂ] Cochain.H1 (rho E x) :=
  (Cochain.restrict (E.monodromy x) (atVertex x).toMonoidHom).comp (E.loopH x)

theorem restrict_injective (x : Point A) : Function.Injective (restrict E x) := by
  intro c d hc
  apply E.loop_injective x (fun y => ⟨edge x y 1⟩)
  have h := congrArg (Cochain.restrict (rho E x) (atVertex x).symm.toMonoidHom) hc
  obtain ⟨b,rfl⟩ := E.class_surjective c
  obtain ⟨b',rfl⟩ := E.class_surjective d
  exact h

theorem change_origin (x y : Point A) (g : A.group) (v : E.fiber y) :
    E.T (edge x y 1) (rho E y g v) = rho E x g (E.T (edge x y 1) v) := by
  change E.T (edge x y 1) (E.T (edge y y g) v) = E.T (edge x x g) (E.T (edge x y 1) v)
  rw [← E.comp,← E.comp]
  exact congrArg (fun p : x ⟶ y => E.T p v)
    (congrArg (edge x y) ((one_mul g).trans (mul_one g).symm))

theorem change_class (x y : Point A) (c : E.H) :
    Canonical.mapH (rho E y) (rho E x) (E.T (edge x y 1)) (change_origin E x y)
      (restrict E y c) = restrict E x c := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  symm
  refine (Submodule.Quotient.eq _).mpr ⟨b.val x y (edge x y 1),Subtype.ext (funext fun g => ?_)⟩
  change b.val x y (edge x y 1) - E.T (edge x x g) (b.val x y (edge x y 1)) =
    b.val x x (edge x x g) - E.T (edge x y 1) (b.val y y (edge y y g))
  have eq : edge x y 1 ≫ edge y y g = edge x x g ≫ edge x y 1 :=
    congrArg (edge x y) ((one_mul g).trans (mul_one g).symm)
  have s := congrArg (b.val x y) eq
  rw [b.property,b.property] at s
  exact sub_eq_sub_iff_add_eq_add.mpr s

theorem push_class {L : LocalSystem (Point A)} (P : E.Flat L) (x : Point A) (c : E.H) :
    restrict L x (P.pushH c) = Canonical.mapH (rho E x) (rho L x) (P.app x)
      (fun g v => P.natural (edge x x g) v) (restrict E x c) := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  rfl

theorem pull_class (L : LocalSystem (Point B)) (f : Cover.Map A B) (x : Point A) (c : L.H) :
    restrict (L.pull (map f)) x (L.pullH (map f) c) =
      Cochain.restrict (rho L ((map f).obj x)) f.hom (restrict L ((map f).obj x) c) := by
  obtain ⟨b,rfl⟩ := L.class_surjective c
  rfl

end Point

end LeanK6.Divisibility.Orbifold
end
