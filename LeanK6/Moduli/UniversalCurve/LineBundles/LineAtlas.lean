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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LinePoints

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace ProjectiveLine

open Data.Moving

variable {R S : Type} [CommRing R] [CommRing S]

def read (i : Bool) (p : Σ _ : Y ⟶ X, Y.unop) : space Y ⟶ line X :=
  (ofPair p.1 (Universal.parameter i p.2)).val

theorem over (i : Bool) (p : Σ _ : Y ⟶ X, Y.unop) : read i p ≫ proj X = send p.1 :=
  (ofPair _ _).property

theorem read_equal (i j : Bool) (p q : Σ _ : Y ⟶ X, Y.unop) :
    read i p = read j q ↔ p.1 = q.1 ∧
      Universal.parameter i p.2 = Universal.parameter j q.2 := by
  rcases p with ⟨f,x⟩
  rcases q with ⟨g,y⟩
  refine ⟨fun h => ?_,?_⟩
  · have e : f = g := send_injective ((over i ⟨f,x⟩).symm.trans
      ((congrArg (· ≫ proj X) h).trans (over j ⟨g,y⟩)))
    subst g
    exact ⟨rfl,(ofPair f).injective (Subtype.ext h)⟩
  · rintro ⟨(rfl : f = g),k⟩
    exact congrArg (fun z => (ofPair f z).val) k

theorem read_injective (i : Bool) : Function.Injective (read (X:=X) (Y:=Y) i) := by
  intro p q e
  obtain ⟨a,b⟩ := (read_equal i i p q).mp e
  exact Sigma.ext a (heq_of_eq (parameter_injective _ b))

theorem mixed (x y : R) :
    Universal.parameter false x = Universal.parameter true y ↔ x * y = 1 := by
  change PLine.mk (Homogeneous.affine x) = PLine.mk ⟨1,y,isCoprime_one_left⟩ ↔ _
  rw [PLine.eq,Homogeneous.Agree,Homogeneous.affine,mul_one]

theorem appears (i j : Bool) (p : Σ _ : Y ⟶ X, Y.unop) :
    IsUnit (if i = j then (1 : Y.unop) else p.2) ↔ ∃ q, read i p = read j q := by
  by_cases h : i = j
  · subst j
    exact iff_of_true (by simp) ⟨p,rfl⟩
  rw [ite_eq_right h]
  have e (x : Y.unop) : Universal.parameter i p.2 = Universal.parameter j x ↔ p.2 * x = 1 := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact mixed _ _
    · rw [eq_comm,mixed,mul_comm]
    · exact (h rfl).elim
  refine ⟨fun k => ⟨⟨p.1,↑k.unit⁻¹⟩,(read_equal _ _ _ _).mpr ⟨rfl,(e _).mpr k.mul_val_inv⟩⟩,?_⟩
  rintro ⟨q,r⟩
  exact IsUnit.of_mul_eq_one_right _ ((mul_comm q.2 p.2).trans ((e q.2).mp ((read_equal _ _ _ _).mp r).2))

def value (i : Bool) (a : Y ⟶ affine X) : space Y ⟶ line X :=
  read i (parameters X Y a)

theorem value_change (i : Bool) (a : Y ⟶ affine X) (g : Z ⟶ Y) :
    send g ≫ value i a = value i (g ≫ a) := by
  unfold value
  rw [parameters_change]
  have h := ofPair_pull (parameters X Y a).1 (Universal.parameter i (parameters X Y a).2) g
  rw [parameter_map] at h
  exact congrArg Subtype.val h

def key (X : Site) (i j : Bool) : (affine X).unop :=
  if i = j then 1 else (Polynomial.X : Polynomial X.unop)

theorem image (i j : Bool) (a : Y ⟶ affine X) :
    IsUnit (Window.asRing a (key X i j)) ↔ ∃ b : Y ⟶ affine X, value i a = value j b := by
  have b : Window.asRing a (key X i j) = if i = j then 1 else (parameters X Y a).2 := by
    rw [key,parameters_x]
    split
    · exact map_one _
    · rfl
  rw [b,appears]
  exact ⟨fun ⟨q,h⟩ => ⟨(parameters X Y).symm q,by rw [value,value,Equiv.apply_symm_apply];exact h⟩,
    fun ⟨b,h⟩ => ⟨parameters X Y b,h⟩⟩

def atlas (X : Site) : Atlas (points (line X)) where
  I := Bool
  U _ := affine X
  point i a := ULift.up (value i a)
  natural i a g := ULift.ext (value_change i a g)
  injective i := fun _ _ h =>
    (parameters _ _).injective (read_injective i (congrArg ULift.down h))
  key := key X
  overlap i j a := (image i j a).trans (exists_congr fun _ =>
    ⟨fun e => ULift.ext e,fun e => congrArg ULift.down e⟩)

end ProjectiveLine

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
