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
public import LeanK6.Divisibility.ProductCategories.Ordinary

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Ring E] [HopfAlgebra K E] [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))
  (he : read be = grid (read b) (cop (read b)))
  (hse : Function.Involutive (HopfAlgebra.antipode K (A := E)))

local notation "𝒞" => RepCat K H
local notation "𝒦" => Center (RepCat K H)
local notation "𝓔" => RepCat K E
local notation "𝓟" => Pair K 𝒞
local notation "P" => Pair K 𝒦
local notation "L" => img b hb (General.F K H)
local notation "G" => pairs b hb hs be hbe he hse
local notation "U" => pairLetter b hb hs be he

local notation "R" => outer b hb be hbe
local notation "O" => ordinary b hb be hbe

include hs in
theorem inverse_half (X : 𝒦) (Y : 𝒞) :
    RepCat.mat (X.2.β Y).inv =
      inverseCross (L X).A (toAct b hb Y.ρ) (antipode (read b)) := by
  let J : Matrix (X.1.V × Y.V) (Y.V × X.1.V) K := RepCat.mat (X.2.β Y).inv
  let A : Coaction (read b) X.1.V := (L X).A
  have k : J * cross A (toAct b hb Y.ρ) = 1 := by
    have h := congrArg RepCat.mat (X.2.β Y).hom_inv_id
    rw [RepCat.mat_comp,RepCat.mat_id] at h
    exact (congrArg (fun z : Matrix (Y.V × X.1.V) (X.1.V × Y.V) K => J * z) (half_eq b hb X.2 Y).symm).trans h
  let W := inverseCross A (toAct b hb Y.ρ) (antipode (read b))
  have h := inverse_right A (toAct b hb Y.ρ) (read_reverse b hb hs)
  change J = W
  calc
    J = J * (cross A (toAct b hb Y.ρ) * W) :=
      (Matrix.mul_one _).symm.trans (congrArg (J * ·) h.symm)
    _ = _ := by rw [← Matrix.mul_assoc,k,Matrix.one_mul]

include hs in
theorem factor_inverse (X : 𝒦) (Y : 𝒞)
    (a c : X.1.V) (d e : Y.V) :
    ∑ i, flipA (read b) (L X).A.mat i a c * (toAct b hb Y.ρ).mat i d e =
      RepCat.mat (X.2.β Y).inv (a,d) (e,c) := by
  rw [inverse_half b hb hs]
  simp only [flipA,inverseCross,rev,swapped,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem external_half (X : P) (Y : 𝓟)
    (a a' : X.left.1.V) (d d' : X.right.1.V)
    (u u' : Y.left.V) (v v' : Y.right.V) :
    RepCat.mat (((G).obj X).2.β ((O).obj Y)).hom ((u,v),(a,d)) ((a',d'),(u',v')) =
      RepCat.mat (X.left.2.β Y.left).hom (u,a) (a',u') *
        RepCat.mat (X.right.2.β Y.right).inv (d,v) (v',d') := by
  change (∑ i : ι × ι, ((L X.left).A.mat i.1 a a' *
      flipA (read b) (L X.right).A.mat i.2 d d') *
      (R Y).ρ (be i) (u,v) (u',v')) =
    halfMat X.left.2 Y.left (u,a) (a',u') * _
  rw [half_eq b hb,← factor_inverse b hb hs]
  change _ = (∑ i, (L X.left).A.mat i a a' * (toAct b hb Y.left.ρ).mat i u u') * _
  rw [sum_prod]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  have h := congrFun (congrFun (outer_basis b hb be hbe Y i j) (u,v)) (u',v')
  rw [h]
  exact mul_mul_mul_comm _ _ _ _

end LeanK6.Divisibility.ProductCenter
end
