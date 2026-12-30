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
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.LocalSystem
open CategoryTheory

universe u v w z

variable {A : Type u} {B : Type w} [Groupoid.{v} A] [Groupoid.{z} B]

theorem back_prism (E : LocalSystem B) {F : B ⥤ B} (p : 𝟭 B ⟶ F) (a : E.H) :
    (E.backward p).pushH (E.pullH F a) = a := by
  rw [← E.prism_class p]
  obtain ⟨c,rfl⟩ := E.class_surjective a
  apply congrArg E.classOf
  exact Subtype.ext (funext fun x => funext fun y => funext fun g =>
    E.backward_forward p x (c.val x y g))

variable (E : LocalSystem B) (e : A ≌ B)

def transferH : (E.pull e.functor).H →ₗ[ℂ] E.H :=
  (E.backward e.counitIso.inv).pushH.comp ((E.pull e.functor).pullH e.inverse)

theorem transfer_pull (a : E.H) : E.transferH e (E.pullH e.functor a) = a := by
  have h : (E.pull e.functor).pullH e.inverse (E.pullH e.functor a) =
      E.pullH (e.inverse ⋙ e.functor) a := by
    obtain ⟨b,rfl⟩ := E.class_surjective a
    rfl
  exact (congrArg (E.backward e.counitIso.inv).pushH h).trans
    (E.back_prism e.counitIso.inv a)

theorem pull_transfer (a : (E.pull e.functor).H) :
    E.pullH e.functor (E.transferH e a) = a := by
  let L := E.pull e.functor
  refine Eq.trans ?_ (L.back_prism e.unitIso.hom a)
  obtain ⟨b,rfl⟩ := L.class_surjective a
  apply congrArg L.classOf
  refine Subtype.ext (funext fun x => funext fun y => funext fun g => ?_)
  have h : e.functor.map (e.unitIso.hom.app x) = e.counitIso.inv.app (e.functor.obj x) := by
    apply (cancel_mono (e.counitIso.hom.app (e.functor.obj x))).mp
    exact (e.functor_unitIso_comp x).trans (e.counitIso.inv_hom_id_app _).symm
  exact congrArg (fun p => E.T p (b.val _ _ (e.inverse.map (e.functor.map g)))) h.symm

def classEquivalence : E.H ≃ₗ[ℂ] (E.pull e.functor).H where
  __ := E.pullH e.functor
  invFun := E.transferH e
  left_inv := E.transfer_pull e
  right_inv := E.pull_transfer e

end LeanK6.Divisibility.Orbifold.LocalSystem
end
