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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Overlap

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


namespace Atlas
variable (P : Atlas F) (i j k : P.I)

def swap : P.V i j ⟶ P.V j i :=
  P.together j i (P.right i j) (P.left i j) (P.agree i j).symm

@[reassoc]
theorem swap_left : P.swap i j ≫ P.left j i = P.right i j :=
  P.together_left _ _ _ _ _

@[reassoc]
theorem swap_right : P.swap i j ≫ P.right j i = P.left i j :=
  P.together_right _ _ _ _ _

theorem swap_id : P.swap i i = 𝟙 _ := by
  apply (cancel_mono (P.left i i)).mp
  rw [P.swap_left,Category.id_comp]
  exact P.injective i (P.agree i i).symm

abbrev triple := pullback (P.left i j) (P.left i k)

def first : P.triple i j k ⟶ P.U i :=
  pullback.fst _ _ ≫ P.left i j

def second : P.triple i j k ⟶ P.U j :=
  pullback.fst _ _ ≫ P.right i j

def third : P.triple i j k ⟶ P.U k :=
  pullback.snd _ _ ≫ P.right i k

theorem agree_triple :
    P.point j (P.second i j k) = P.point k (P.third i j k) := by
  rw [second,third,← P.agree_after,← P.agree_after,pullback.condition]

def rotate : P.triple i j k ⟶ P.triple j k i :=
  pullback.lift (P.together j k _ _ (P.agree_triple i j k))
    (pullback.fst _ _ ≫ P.swap i j) (by rw [P.together_left,Category.assoc,P.swap_left]; rfl)

theorem rotate_snd : P.rotate i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ P.swap i j :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem rotate_first : P.rotate i j k ≫ P.first j k i = P.second i j k := by
  rw [Atlas.first,← Category.assoc,rotate,pullback.lift_fst,P.together_left]

@[reassoc]
theorem rotate_second : P.rotate i j k ≫ P.second j k i = P.third i j k := by
  rw [Atlas.second,← Category.assoc,rotate,pullback.lift_fst,P.together_right]

@[reassoc]
theorem rotate_third : P.rotate i j k ≫ P.third j k i = P.first i j k := by
  rw [third,← Category.assoc,P.rotate_snd,Category.assoc,P.swap_right]
  rfl

instance mono_first : Mono (P.first i j k) := by
  unfold first
  infer_instance

theorem cocycle : P.rotate i j k ≫ P.rotate j k i ≫ P.rotate k i j = 𝟙 _ := by
  apply (cancel_mono (P.first i j k)).mp
  rw [Category.assoc,Category.assoc,P.rotate_first,P.rotate_second,P.rotate_third,Category.id_comp]

def glue : CategoryTheory.GlueData Site where
  J := P.I
  U := P.U
  V := fun p => P.V p.1 p.2
  f := P.left
  t := P.swap
  t_id := P.swap_id
  t' := P.rotate
  t_fac := P.rotate_snd
  cocycle := P.cocycle

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
