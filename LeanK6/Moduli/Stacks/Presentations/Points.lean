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

public import LeanK6.Moduli.Stacks.Presentations.Groupoid
public import LeanK6.Moduli.Stacks.Orbifolds.Atlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Presentation
open CategoryTheory Orbifold Topology

variable (X : Presentation)

def Obj := X.U.C

instance : TopologicalSpace X.Obj := inferInstanceAs (TopologicalSpace X.U.C)

def point : X.Obj ≃ₜ X.U.C := Homeomorph.refl _

instance : T2Space X.Obj := inferInstanceAs (T2Space X.U.C)

theorem id_left (a : X.R.C) (x : X.U.C) (h : X.s.map a = x) :
    X.transport (X.identity x) a ((X.rule.te _).trans h.symm) = a := by
  subst x
  exact X.rule.left a

theorem id_right (a : X.R.C) (x : X.U.C) (h : X.t.map a = x) :
    X.transport a (X.identity x) (h.trans (X.rule.se _).symm) = a := by
  subst x
  exact X.rule.right a

instance : CategoryTheory.Groupoid.{0} X.Obj where
  Hom x y := {a : X.R.C // X.s.map a = X.point x ∧ X.t.map a = X.point y}
  id x := ⟨X.identity (X.point x),X.rule.se _,X.rule.te _⟩
  comp a b := ⟨X.transport a.1 b.1 (a.2.2.trans b.2.1.symm),
    (X.start _ _ _).trans a.2.1,(X.stop _ _ _).trans b.2.2⟩
  id_comp a := Subtype.ext (X.id_left _ _ a.2.1)
  comp_id a := Subtype.ext (X.id_right _ _ a.2.2)
  assoc a b c := Subtype.ext (X.rule.assoc a.1 b.1 c.1 (a.2.2.trans b.2.1.symm)
    (b.2.2.trans c.2.1.symm))
  inv a := ⟨X.reverse a.1,(X.rule.si _).trans a.2.2,(X.rule.ti _).trans a.2.1⟩
  inv_comp a := Subtype.ext ((X.rule.left_inv a.1).trans (congrArg X.identity a.2.2))
  comp_inv a := Subtype.ext ((X.rule.right_inv a.1).trans (congrArg X.identity a.2.1))

abbrev raw {x y : X.Obj} (f : x ⟶ y) : X.R.C :=
  (show {a : X.R.C // X.s.map a = X.point x ∧ X.t.map a = X.point y} from f).val

theorem raw_s {x y : X.Obj} (f : x ⟶ y) : X.s.map (X.raw f) = X.point x := f.property.1

theorem raw_t {x y : X.Obj} (f : x ⟶ y) : X.t.map (X.raw f) = X.point y := f.property.2

def arrow {x y : X.Obj} (a : X.R.C) (h : X.s.map a = X.point x) (k : X.t.map a = X.point y) :
    x ⟶ y := ⟨a,h,k⟩

theorem raw_heq {x y x' y' : X.Obj} (f : x ⟶ y) (g : x' ⟶ y') (h : X.raw f = X.raw g) :
    HEq f g := by
  have hx : x = x' := X.point.injective ((X.raw_s f).symm.trans ((congrArg X.s.map h).trans (X.raw_s g)))
  have hy : y = y' := X.point.injective ((X.raw_t f).symm.trans ((congrArg X.t.map h).trans (X.raw_t g)))
  subst x' y'
  exact heq_of_eq (Subtype.ext h)

def code (a : Orbifold.Arrow X.Obj) : X.R.C := X.raw a.hom

def read (a : X.R.C) : Orbifold.Arrow X.Obj :=
  ⟨X.point.symm (X.s.map a),X.point.symm (X.t.map a),X.arrow a rfl rfl⟩

instance : TopologicalSpace (Orbifold.Arrow X.Obj) := TopologicalSpace.induced X.code inferInstance

theorem continuous_code : Continuous X.code := continuous_induced_dom

theorem continuous_arrows {T : Type} [TopologicalSpace T] (f : T → Orbifold.Arrow X.Obj) :
    Continuous f ↔ Continuous (X.code ∘ f) := continuous_induced_rng

def atlas : Orbifold.Atlas where
  Obj := X.Obj
  source := by
    have e : (Orbifold.Arrow.src (X:=X.Obj)) = X.point.symm ∘ X.s.map ∘ X.code :=
      funext fun a => (congrArg X.point.symm (X.raw_s a.hom)).symm
    rw [e]
    exact X.point.symm.continuous.comp (X.s.continuous.comp X.continuous_code)
  target := by
    have e : (Orbifold.Arrow.tgt (X:=X.Obj)) = X.point.symm ∘ X.t.map ∘ X.code :=
      funext fun a => (congrArg X.point.symm (X.raw_t a.hom)).symm
    rw [e]
    exact X.point.symm.continuous.comp (X.t.continuous.comp X.continuous_code)
  unit := (X.continuous_arrows _).mpr (X.e.continuous.comp X.point.continuous)

end LeanK6.Divisibility.Algebraic.Presentation
end
