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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCover
public import LeanK6.Moduli.UniversalCurve.StableFamilies.SchemeCover
public import LeanK6.Moduli.UniversalCurve.Deformations.Velocity
public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedTests

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

def Has (F : A ⟶ line S) (u : space Y ⟶ A) (b : Bool) (x : Y.unop) : Prop :=
  ∃ f : Y ⟶ S, u ≫ F = ProjectiveLine.read b ⟨f,x⟩

structure Parallel (F G : A ⟶ line S) : Prop where
  over : F ≫ proj S = G ≫ proj S
  same : ∀ a, F.left a = G.left a

theorem Has.restrict (h : Has F u b x) (g : Z ⟶ Y) :
    Has F (send g ≫ u) b (g.unop.hom x) := by
  obtain ⟨f,h⟩ := h
  refine ⟨g ≫ f,?_⟩
  rw [Category.assoc,h]
  have e := ofPair_pull f (Universal.parameter b x) g
  rw [Universal.parameter_map] at e
  exact congrArg Subtype.val e

theorem Has.unique (h : Has F u b x) (k : Has F u b y) : x = y := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact Universal.parameter_injective b
    ((read_equal b b ⟨f,x⟩ ⟨g,y⟩).mp (h.symm.trans k)).2

theorem Has.both (h : Has F u false x) (k : Has F u true y) : x * y = 1 := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact (mixed x y).mp ((read_equal false true ⟨f,x⟩ ⟨g,y⟩).mp (h.symm.trans k)).2

theorem Has.change (h : Has F u b x) (e : u ≫ F = u ≫ G) : Has G u b x :=
  h.imp fun _ r => e.symm.trans r

def region (S : Site) (b : Bool) := Set.range (ProjectiveLine.ι S b).left

theorem region_open (S : Site) (b : Bool) : IsOpen (region S b) :=
  (ProjectiveLine.ι S b).left.isOpenMap.isOpen_range

theorem Has.mem (h : Has F u b x) (t : (space Y).left) :
    F.left (u.left t) ∈ region S b := by
  obtain ⟨f,h⟩ := h
  let a : Y ⟶ affine S := (parameters S Y).symm ⟨f,x⟩
  have l : u ≫ F = send a ≫ ProjectiveLine.ι S b := by
    rw [h,on_chart,ProjectiveLine.value,show parameters S Y a = ⟨f,x⟩ from Equiv.apply_symm_apply _ _]
  exact ⟨(send a).left t,congrArg (fun v : space Y ⟶ line S => v.left t) l.symm⟩

theorem has_of_mem (h : ∀ t, F.left (u.left t) ∈ region S b) :
    ∃ x, Has F u b x := by
  obtain ⟨v,e⟩ := factor_open (ProjectiveLine.ι S b) (u ≫ F)
    (by rintro _ ⟨t,rfl⟩;exact h t)
  obtain ⟨a,rfl⟩ := send_surjective v
  exact ⟨_,_,e.symm.trans (on_chart b a)⟩

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
