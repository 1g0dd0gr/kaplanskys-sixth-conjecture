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

public import LeanK6.Moduli.Stacks.Orbifolds.Presentation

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

namespace Point

variable {A B : Cover} (h : Theory) (s : h.Str A) {t : h.Str B}

theorem form_flat {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (r : A.group →* Module.End ℂ X) (q : A.group →* Module.End ℂ Y)
    (u : X →ₗ[ℂ] Y) (hu : ∀ g v, u (r g v) = q g (u v))
    (hr : Semisimple r) (hq : Semisimple q) (c : Cochain.H1 r) (x y : A.space) :
    h.form s q (Canonical.mapH r q u hu c) x y = u (h.form s r c x y) := by
  have e := (h.lift_natural s (MonoidHom.id A.group) id y r q hr hq).map u hu c x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact e

theorem form_deck {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (r : A.group →* Module.End ℂ X) (hr : Semisimple r) (c : Cochain.H1 r)
    (g : A.group) (x y : A.space) :
    h.form s r c (g • x) (g • y) = r g (h.form s r c x y) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨F,eq,move⟩ := h.deck s r hr z
  rw [← eq,← eq,move,move]
  change r g (F x) + z.val g - (r g (F y) + z.val g) = r g (F x - F y)
  rw [map_sub,add_sub_add_right_eq_sub]

variable (E : LocalSystem (Point A)) (ss : E.Semisimple)

include ss in
theorem change_form (c : E.H) (x y : Point A) (u v : A.space) :
    h.form s (rho E x) (restrict E x c) u v =
      E.T (edge x y 1) (h.form s (rho E y) (restrict E y c) u v) := by
  rw [← change_class E x y c]
  exact form_flat h s _ _ _ (change_origin E x y) (split E ss y) (split E ss x) _ u v

def integral (c : E.H) {x y : Point A} (p : x ⟶ y) : E.fiber x :=
  h.form s (rho E x) (restrict E x c) (finish p) x.lift

include ss in
theorem integral_comp (c : E.H) {x y z : Point A} (p : x ⟶ y) (q : y ⟶ z) :
    integral h s E c (p ≫ q) = integral h s E c p + E.T p (integral h s E c q) := by
  unfold integral
  rw [finish_comp,← sub_eq_iff_eq_add',h.form_sub s _ (split E ss x)]
  change h.form s (rho E x) (restrict E x c) (label p • finish q) (label p • y.lift) = _
  rw [form_deck h s _ (split E ss x),change_form h s E ss c x y]
  change E.T (edge x x (label p)) (E.T (edge x y 1) _) = _
  rw [← E.comp,show edge x x (label p) ≫ edge x y 1 = p from
    congrArg (edge x y) (mul_one (label p))]

def integralLift (ss : E.Semisimple) : E.H →ₗ[ℂ] E.Z where
  toFun c := ⟨fun _ _ p => integral h s E c p,fun _ _ _ p q => integral_comp h s E ss c p q⟩
  map_add' a b := by
    refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
    change integral h s E (a + b) p = integral h s E a p + integral h s E b p
    unfold integral
    rw [map_add,map_add]; rfl
  map_smul' r a := by
    refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
    change integral h s E (r • a) p = r • integral h s E a p
    unfold integral
    rw [map_smul,map_smul]; rfl

theorem integral_class (c : E.H) : E.classOf (integralLift h s E ss c) = c := by
  obtain ⟨z,rfl⟩ := E.class_surjective c
  by_cases hp : Nonempty (Point A)
  · obtain ⟨x⟩ := hp
    apply restrict_injective E x
    let w := Cochain.resZ (E.monodromy x) (atVertex x).toMonoidHom (E.loopZ x z)
    obtain ⟨F,eq,move⟩ := h.deck s (rho E x) (split E ss x) w
    refine (Submodule.Quotient.eq _).mpr ⟨- F x.lift,Subtype.ext (funext fun g => ?_)⟩
    change - F x.lift - rho E x g (- F x.lift) =
      h.form s (rho E x) (Submodule.Quotient.mk w) (g • x.lift) x.lift - w.val g
    rw [← eq,move,map_neg]
    change _ = rho E x g (F x.lift) + w.val g - F x.lift - w.val g
    abel
  · exact congrArg E.classOf (Subtype.ext (funext fun x => (hp ⟨x⟩).elim))

theorem integral_natural {L : LocalSystem (Point A)} (P : E.Flat L) (tt : L.Semisimple)
    (c : E.H) :
    integralLift h s L tt (P.pushH c) = P.pushZ (integralLift h s E ss c) := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
  change integral h s L (P.pushH c) p = P.app x (integral h s E c p)
  unfold integral
  rw [push_class]
  exact form_flat h s _ _ _ _ (split E ss x) (split L tt x) _ _ _

def canonical : Representatives (Point A) where
  lift := integralLift h s
  represents := integral_class h s
  natural P ss tt c := integral_natural h s _ ss P tt c

theorem admissible {f : Cover.Map A B} (hf : h.Alg s t f) :
    (canonical h s).Admissible (canonical h t) (map f) := by
  refine ⟨fun L sl x =>
    (h.semisimple hf _ (split L sl ((map f).obj x))).onto
      (f := (atVertex x).symm.toMonoidHom) (atVertex x).symm.surjective,?_⟩
  · intro L sl c
    refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
    change integral h s (L.pull (map f)) (L.pullH (map f) c) p = integral h t L c ((map f).map p)
    unfold integral
    rw [pull_class,finish_map]
    exact h.pull hf _ (split L sl ((map f).obj x)) _ _ _

end Point

end LeanK6.Divisibility.Orbifold
end
