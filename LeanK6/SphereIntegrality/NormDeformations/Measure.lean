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
public import LeanK6.SphereIntegrality.NormDeformations.Cap
public import LeanK6.SphereIntegrality.IntegralModels.Continuation

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
variable {X K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}
    {p : X → Fin n → ℝ} {B : X → IsoMat n K} {a b θ : ℝ}
    {x y z : X} {U V W : IsoMat n (Series K)}

def frame (B : X → IsoMat n K) (x y : X) (U : IsoMat n (Series K)) : Sq n (Series K) :=
  put K n (B x).val * U.val * put K n ((B y)⁻¹).val

omit [IsUltrametricDist K] in
theorem frame_one (B : X → IsoMat n K) (x : X) : frame B x x 1 = 1 := by
  rw [frame,Units.val_one,mul_one,← map_mul,Units.mul_inv,map_one]

omit [IsUltrametricDist K] in
theorem frame_mul (B : X → IsoMat n K) (x y z : X) (U V : IsoMat n (Series K)) :
    frame B x y U * frame B y z V = frame B x z (U*V) := by
  have e : put K n ((B y)⁻¹).val * put K n (B y).val = 1 := by
    rw [← map_mul,Units.inv_mul,map_one]
  unfold frame
  simp only [Units.val_mul,← mul_assoc]
  rw [mul_assoc _ (put K n ((B y)⁻¹).val) _,e,mul_one]

def Range (p : X → Fin n → ℝ) (B : X → IsoMat n K) (θ : ℝ) (x y : X) (a : ℝ)
    (U : IsoMat n (Series K)) : Prop :=
  Both (p x) (p y) θ a (frame B x y U) ∧ Both (p y) (p x) θ a (frame B y x U⁻¹)

def Reach (p : X → Fin n → ℝ) (B : X → IsoMat n K) (θ : ℝ) (x y : X) (a : ℝ)
    (U : IsoMat n (Series K)) : Prop :=
  value K n U.val = 1 ∧ Range p B θ x y a U

def Error (p : X → Fin n → ℝ) (B : X → IsoMat n K) (x y : X) (a : ℝ)
    (U V : IsoMat n (Series K)) : Prop :=
  Cap (p x) (p y) a (frame B x y U - frame B x y V)

theorem Range.mul (h : Range p B θ x y a U) (g : Range p B θ y z b V) :
    Range p B θ x z (a+b) (U*V) := by
  constructor
  · rw [← frame_mul _ _ y]; exact h.1.mul g.1
  · rw [_root_.mul_inv_rev,← frame_mul _ _ y,add_comm]; exact g.2.mul h.2

theorem Error.left (h : Range p B θ x y a U) (g : Error p B y z b V W) :
    Error p B x z (a+b) (U*V) (U*W) := by
  rw [Error,← frame_mul _ _ y,← frame_mul _ _ y,← mul_sub]
  exact h.1.1.mul g

theorem Error.right (h : Error p B x y a U V) (g : Range p B θ y z b W) :
    Error p B x z (a+b) (U*W) (V*W) := by
  rw [Error,← frame_mul _ _ y,← frame_mul _ _ y,← sub_mul]
  exact Cap.mul h g.1.1

omit [IsUltrametricDist K] in
theorem Reach.inv (h : Reach p B θ x y a U) : Reach p B θ y x a U⁻¹ := by
  refine ⟨?_,h.2.2,by rw [inv_inv]; exact h.2.1⟩
  have e := congrArg (value K n) U.mul_inv
  rw [map_mul,h.1,one_mul,map_one] at e
  exact e

theorem Reach.mul (h : Reach p B θ x y a U) (g : Reach p B θ y z b V) :
    Reach p B θ x z (a+b) (U*V) := by
  exact ⟨by rw [Units.val_mul,map_mul,h.1,g.1,one_mul],h.2.mul g.2⟩

omit [IsUltrametricDist K] in
theorem Reach.mono (t : 0 ≤ θ) (h : Reach p B θ x y a U) (ab : a ≤ b) :
    Reach p B θ x y b U := ⟨h.1,h.2.1.mono t ab,h.2.2.mono t ab⟩

def estimate (p : X → Fin n → ℝ) (B : X → IsoMat n K) {θ : ℝ} (t : 0 ≤ θ) :
    Estimate X (IsoMat n (Series K)) where
  bd := Reach p B θ
  gap := Error p B
  id := fun _ => ⟨by rw [Units.val_one,map_one],by rw [frame_one]; exact Both.one _,
    by rw [inv_one,frame_one]; exact Both.one _⟩
  mono := fun h ab => h.mono t ab
  mul := fun h g => h.mul g
  inv := fun h => h.inv
  refl := by intros; rw [Error,sub_self]; exact Cap.zero _ _ _
  symm := by
    intro _ _ _ _ _ h
    rw [Error,← neg_sub]
    exact Cap.neg h
  trans := by
    intro _ _ _ U V W h g
    rw [Error,← sub_add_sub_cancel _ (frame B _ _ V)]
    exact Cap.add h g
  relax := fun h le => Cap.mono h le
  left := fun h g => Error.left h.2 g
  right := fun h g => Error.right h g.2

end Tilt
end SphereIntegrality
end
