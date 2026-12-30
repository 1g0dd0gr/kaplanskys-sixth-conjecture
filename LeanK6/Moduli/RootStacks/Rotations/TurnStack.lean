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

public import LeanK6.Moduli.RootStacks.Rotations.TurnFrame
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchResult
public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProductUniversal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

def apply (x : Local 3 r S) : Framed 3 r S :=
  ⟨_,turn (RootComparison.Etale.read x).frame⟩

def transform {x y : Local 3 r S} (p : x ⟶ y) : apply x ⟶ apply y :=
  send (frameHom _ _ p)

theorem apply_pull (f : T ⟶ S) (x : Local 3 r S) : (apply x).pull f = apply (x.pull f) := by
  change Framed.mk (S:=T) _ ((turn (RootComparison.Etale.read x).frame).push _) =
    Framed.mk (S:=T) _ (turn (RootComparison.Etale.read (x.pull f)).frame)
  rw [turn_push,read_pull,Slice.frame_push]
  rfl

def rule (r : ℕ) [NeZero r] : Rule (roots 3 r) (roots 3 r) 3 r where
  obj x _ := apply x
  map p _ := transform p
  map_id x _ := send_id (RootComparison.Etale.read x).frame
  map_comp p _ p' _ := send_join (frameHom _ _ p) (frameHom _ _ p')
  pull f x _ := apply_pull f x
  natural {_ _} f {_ _ _ _} p q := by
    apply Framed.hom_ext
    intro k
    simp only [Framed.scale_comp,Framed.scale_eqToHom,mul_one,one_mul]
    rfl

def pair (r : ℕ) [NeZero r] : Stack.Map (curves 3 r) (curves 3 r) (curves 3 r) :=
  (rule r).morphism

def algebraic (r : ℕ) [NeZero r] :
    Pseudofunctor.StrongTrans (curves 3 r).X.F (curves 3 r).X.F :=
  Diagram.pair (Pseudofunctor.StrongTrans.id _) (Pseudofunctor.StrongTrans.id _) ≫ pair r

abbrev localPair (r : ℕ) [NeZero r] := (Stack.present (pair r)).alg () ()

def total (r : ℕ) [NeZero r] :
    (curves 3 r).Orb × (curves 3 r).Orb ⥤ (curves 3 r).Orb :=
  CategoryTheory.Functor.uncurry.obj (Stack.present (pair r)).family.flip

def orbit (r : ℕ) [NeZero r] : (curves 3 r).Orb ⥤ (curves 3 r).Orb :=
  ((𝟭 _).prod' (𝟭 _)) ⋙ total r

theorem app (W : Site) :
    ((algebraic r).app ⟨op W⟩).toFunctor =
      ((𝟭 _).prod' (𝟭 _)) ⋙ (rule r).apply W := rfl

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
