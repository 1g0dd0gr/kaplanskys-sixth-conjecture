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

public import LeanK6.Rigidity.Coinvariants.Unit
public import LeanK6.Rigidity.BoundaryForms.Rooted

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

open CategoryTheory LeanK6.Divisibility.Orbifold
variable {B : Type} [Groupoid.{0} B] {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : LocalSystem B) (e : ∀ x, E.fiber x ≃ₗ[ℂ] V)

def change : LocalSystem B where
  fiber _ := V
  finite x := Module.Finite.of_surjective (e x).toLinearMap (e x).surjective
  T {x y} a := (e x).toLinearMap.comp ((E.T a).comp (e y).symm.toLinearMap)
  id x z := by
    change e x (E.T (𝟙 x) ((e x).symm z)) = z
    rw [E.id,LinearEquiv.apply_symm_apply]
  comp {x y z} a b w := by
    change e x (E.T (a ≫ b) ((e z).symm w)) =
      e x (E.T a ((e y).symm (e y (E.T b ((e z).symm w)))))
    rw [E.comp,LinearEquiv.symm_apply_apply]

def send : E.Flat (change E e) where
  app x := (e x).toLinearMap
  natural {x y} a z := by
    change e x (E.T a z) = e x (E.T a ((e y).symm (e y z)))
    rw [LinearEquiv.symm_apply_apply]

def back : (change E e).Flat E where
  app x := (e x).symm.toLinearMap
  natural {x _} _ _ := (e x).symm_apply_apply _

theorem change_semisimple (h : E.Semisimple) : (change E e).Semisimple :=
  fun x => (h x).transport (e x) (fun g v => (send E e).natural g v)

theorem cancel (z : E.H) : (back E e).pushH ((send E e).pushH z) = z := by
  obtain ⟨b,rfl⟩ := E.class_surjective z
  apply congrArg E.classOf
  exact Subtype.ext (funext fun x => funext fun y => funext fun u =>
    (e x).symm_apply_apply (b.val x y u))

theorem send_zero (z : E.H) : (send E e).pushH z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  exact (cancel E e z).symm.trans (by rw [h,map_zero])

end LeanK6.Divisibility.Coinvariants
end
