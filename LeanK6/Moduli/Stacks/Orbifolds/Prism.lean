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

public import LeanK6.Moduli.Stacks.Orbifolds.Paths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped CategoryTheory.Prod
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

variable {A : Type u} [Groupoid.{v} A] {B : Type w} [Groupoid.{z} B]

namespace LocalSystem

variable (E : LocalSystem B) {F G : A ⥤ B} (α : F ⟶ G)

theorem square {x y : A} (p : x ⟶ y) (a : E.fiber (G.obj y)) :
    E.T (F.map p) (E.T (α.app y) a) = E.T (α.app x) (E.T (G.map p) a) := by
  rw [← E.comp,α.naturality p,E.comp]

def backward : (E.pull G).Flat (E.pull F) where
  app x := E.T (α.app x)
  natural p t := (E.square α p t).symm

def forward : (E.pull F).Flat (E.pull G) where
  app x := (E.parallel (α.app x)).toLinearMap
  natural {x y} p t := by
    change E.parallel (α.app x) (E.T (F.map p) t) = E.T (G.map p) (E.parallel (α.app y) t)
    apply (E.parallel (α.app x)).symm.injective
    change E.T (α.app x) _ = E.T (α.app x) _
    rw [E.T_parallel,← E.square α p,E.T_parallel]

theorem forward_backward (x : A) (a : (E.pull G).fiber x) :
    (E.forward α).app x ((E.backward α).app x a) = a :=
  E.parallel_T (α.app x) a

theorem backward_forward (x : A) (a : (E.pull F).fiber x) :
    (E.backward α).app x ((E.forward α).app x a) = a :=
  E.T_parallel (α.app x) a

def prism (b : E.Z) (x : A) : E.fiber (G.obj x) :=
  E.parallel (α.app x) (b.val _ _ (α.app x))

theorem prism_formula (b : E.Z) {x y : A} (p : x ⟶ y) :
    E.parallel (α.app x) (b.val _ _ (F.map p)) - b.val _ _ (G.map p) =
    E.prism α b x - E.T (G.map p) (E.prism α b y) := by
  have s := congrArg (b.val (F.obj x) (G.obj y)) (α.naturality p)
  rw [b.property,b.property] at s
  have e := congrArg (E.parallel (α.app x)) s
  have h : E.parallel (α.app x) (E.T (F.map p) (b.val _ _ (α.app y))) =
      E.T (G.map p) (E.parallel (α.app y) (b.val _ _ (α.app y))) :=
    (E.forward α).natural p _
  rw [map_add,map_add,E.parallel_T,h] at e
  change _ = E.parallel (α.app x) _ - E.T (G.map p) (E.parallel (α.app y) _)
  exact sub_eq_sub_iff_add_eq_add.mpr e

theorem prism_coboundary (b : E.Z) :
    (E.forward α).pushZ (E.pullZ F b) - E.pullZ G b = (E.pull G).delta (E.prism α b) :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun p => E.prism_formula α b p)

theorem prism_class (c : E.H) :
    (E.forward α).pushH (E.pullH F c) = E.pullH G c := by
  obtain ⟨b,rfl⟩ := E.class_surjective c
  exact (Submodule.Quotient.eq _).mpr ⟨E.prism α b,(E.prism_coboundary α b).symm⟩

end LocalSystem

structure Representatives (A : Type u) [Groupoid.{v} A] where
  lift : ∀ E : LocalSystem A, E.Semisimple → E.H →ₗ[ℂ] E.Z
  represents : ∀ (E : LocalSystem A) ss c, E.classOf (lift E ss c) = c
  natural : ∀ {E L : LocalSystem A} (P : E.Flat L) ss tt c,
    lift L tt (P.pushH c) = P.pushZ (lift E ss c)

namespace Representatives

variable (a : Representatives A) (b : Representatives B)

structure Admissible (F : A ⥤ B) : Prop where
  semisimple : ∀ (E : LocalSystem B), E.Semisimple → (E.pull F).Semisimple
  pull : ∀ (E : LocalSystem B) ss c, a.lift (E.pull F) (semisimple E ss) (E.pullH F c) =
    E.pullZ F (b.lift E ss c)

variable {a b} {F G : A ⥤ B} (hF : a.Admissible b F) (hG : a.Admissible b G)
  (E : LocalSystem B) (ss : E.Semisimple) (c : E.H)

include hF hG in
theorem homotopy (α : F ⟶ G) :
    E.pullZ G (b.lift E ss c) = (E.forward α).pushZ (E.pullZ F (b.lift E ss c)) := by
  rw [← hG.pull E ss c,← hF.pull E ss c,← a.natural, E.prism_class]

include hF hG in
theorem along (α : F ⟶ G) {x y : A} (p : x ⟶ y) :
    (b.lift E ss c).val _ _ (G.map p) =
    E.parallel (α.app x) ((b.lift E ss c).val _ _ (F.map p)) :=
  congrArg (fun w : (E.pull G).Z => w.val x y p) (homotopy hF hG E ss c α)

include hF in
theorem vanishes (hc : E.pullH F c = 0) : E.pullZ F (b.lift E ss c) = 0 := by
  rw [← hF.pull E ss c,hc,map_zero]

include hF hG in
theorem equivariant (P : (E.pull F).Flat (E.pull G))
    (hc : P.pushH (E.pullH F c) = E.pullH G c) :
    E.pullZ G (b.lift E ss c) = P.pushZ (E.pullZ F (b.lift E ss c)) := by
  rw [← hG.pull E ss c,← hF.pull E ss c,← a.natural,hc]

end Representatives

universe u' v'
variable {D : Type u'} [Groupoid.{v'} D]

def atPoint (f : A × D ⥤ B) (d : D) : A ⥤ B := CategoryTheory.Prod.sectL A d ⋙ f

def alongPath (f : A × D ⥤ B) {d d' : D} (γ : d ⟶ d') :
    atPoint f d ⟶ atPoint f d' where
  app x := f.map (𝟙 x ×ₘ γ)
  naturality {x y} p := by
    change f.map (p ×ₘ 𝟙 d) ≫ f.map (𝟙 y ×ₘ γ) = f.map (𝟙 x ×ₘ γ) ≫ f.map (p ×ₘ 𝟙 d')
    rw [← f.map_comp,← f.map_comp]
    congr 1
    exact Prod.ext ((Category.comp_id p).trans (Category.id_comp p).symm)
      ((Category.id_comp γ).trans (Category.comp_id γ).symm)

theorem path_lemma_4_1 {a : Representatives A} {b : Representatives B} (f : A × D ⥤ B)
    (E : LocalSystem B) (ss : E.Semisimple) (c : E.H)
    {d d' : D} (γ : d ⟶ d')
    (hd : a.Admissible b (atPoint f d)) (hd' : a.Admissible b (atPoint f d'))
    {x y : A} (p : x ⟶ y) :
    (b.lift E ss c).val _ _ (f.map (p ×ₘ 𝟙 d')) =
      E.parallel (f.map (𝟙 x ×ₘ γ)) ((b.lift E ss c).val _ _ (f.map (p ×ₘ 𝟙 d))) :=
  Representatives.along hd hd' E ss c (alongPath f γ) p

end LeanK6.Divisibility.Orbifold
end
