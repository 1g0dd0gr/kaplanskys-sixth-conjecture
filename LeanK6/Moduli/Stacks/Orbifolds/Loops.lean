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
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

namespace LocalSystem

variable {A : Type u} [Groupoid.{v} A] (E : LocalSystem A) (b : E.Z)

theorem parallel_id (x : A) (a : E.fiber x) : E.parallel (𝟙 x) a = a := by
  have e := E.parallel_T (𝟙 x) a
  rwa [E.id] at e

theorem cocycle_id (x : A) : b.val x x (𝟙 x) = 0 := by
  have e := b.property x x x (𝟙 x) (𝟙 x)
  rw [Category.id_comp,E.id] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

def affine {x y : A} (p : x ⟶ y) (a : E.fiber y) : E.fiber x :=
  E.T p a + b.val x y p

theorem affine_comp {x y t : A} (p : x ⟶ y) (q : y ⟶ t) (a : E.fiber t) :
    E.affine b (p ≫ q) a = E.affine b p (E.affine b q a) := by
  unfold affine
  rw [E.comp,b.property,map_add]
  abel

theorem affine_id (x : A) (a : E.fiber x) : E.affine b (𝟙 x) a = a := by
  rw [affine,E.id,E.cocycle_id,add_zero]

theorem class_zero :
    E.classOf b = 0 ↔ ∃ f : ∀ x, E.fiber x, ∀ x y (p : x ⟶ y), E.affine b p (f y) = f x := by
  rw [classOf,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨f,fun x y p => ?_⟩
    change E.T p (f y) + (f x - E.T p (f y)) = f x
    abel
  · rintro ⟨f,hf⟩
    refine ⟨f,Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)⟩
    change f x - E.T p (f y) = b.val x y p
    exact sub_eq_of_eq_add' (hf x y p).symm

variable (x : A) (connected : ∀ y : A, Nonempty (x ⟶ y))

include connected in
theorem common_fixed :
    E.classOf b = 0 ↔ ∃ t : E.fiber x, ∀ p : x ⟶ x, E.affine b p t = t := by
  rw [E.class_zero]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f x,hf x x⟩
  · rintro ⟨t,ht⟩
    let s : ∀ y : A, x ⟶ y := fun y => (connected y).some
    refine ⟨fun y => E.affine b (Groupoid.inv (s y)) t,fun y z p => ?_⟩
    have e := congrArg (E.affine b (Groupoid.inv (s y))) (ht (s y ≫ p ≫ Groupoid.inv (s z)))
    rw [← E.affine_comp,← Category.assoc,Groupoid.inv_comp,Category.id_comp,E.affine_comp] at e
    exact e

include connected in
theorem loop_injective : Function.Injective (E.loopH x) := by
  intro c c' h
  apply sub_eq_zero.mp
  have e : E.loopH x (c - c') = 0 := by rw [map_sub,h,sub_self]
  generalize c - c' = d at e ⊢
  obtain ⟨z,rfl⟩ := E.class_surjective d
  rw [E.common_fixed z x connected]
  let r := Cochain.rep (E.monodromy x) (E.loopZ x z)
  exact (r.principal_iff).mp ((Cochain.class_zero r).mp e)

def extendZ (s : ∀ y : A, x ⟶ y) (z : Cochain.Z (E.monodromy x)) : E.Z where
  val y t p := E.parallel (s y) (z.val (s y ≫ p ≫ Groupoid.inv (s t)))
  property := by
    intro y t w p q
    dsimp only
    let i : x ⟶ x := s y ≫ p ≫ Groupoid.inv (s t)
    let j : x ⟶ x := s t ≫ q ≫ Groupoid.inv (s w)
    have ij : (s y ≫ (p ≫ q) ≫ Groupoid.inv (s w)) = i * j := by
      change _ = (s y ≫ p ≫ Groupoid.inv (s t)) ≫ s t ≫ q ≫ Groupoid.inv (s w)
      simp only [Category.assoc,Groupoid.inv_eq_inv,IsIso.inv_hom_id_assoc]
    rw [ij,z.property i j,map_add]
    congr 1
    change E.parallel (s y) (E.T (s y ≫ p ≫ Groupoid.inv (s t)) (z.val j)) =
      E.T p (E.parallel (s t) (z.val j))
    rw [E.comp,E.parallel_T,E.comp]
    rfl

include connected in
theorem loop_surjective : Function.Surjective (E.loopH x) := by
  intro c
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  let r : ∀ y : A, x ⟶ y := fun y => (connected y).some
  let s : ∀ y : A, x ⟶ y := fun y => Groupoid.inv (r x) ≫ r y
  have h : s x = 𝟙 x := Groupoid.inv_comp (r x)
  refine ⟨E.classOf (E.extendZ x s z),congrArg Submodule.Quotient.mk ?_⟩
  apply Subtype.ext
  funext p
  change E.parallel (s x) (z.val (s x ≫ p ≫ Groupoid.inv (s x))) = z.val p
  rw [h,E.parallel_id]
  simp

def loopEquiv (connected : ∀ y : A, Nonempty (x ⟶ y)) :
    E.H ≃ₗ[ℂ] Cochain.H1 (E.monodromy x) :=
  LinearEquiv.ofBijective (E.loopH x) ⟨E.loop_injective x connected,E.loop_surjective x connected⟩

end LocalSystem

end LeanK6.Divisibility.Orbifold
end
