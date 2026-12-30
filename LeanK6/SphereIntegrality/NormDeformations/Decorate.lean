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
public import LeanK6.SphereIntegrality.NormDeformations.Measure
public import LeanK6.SphereIntegrality.NormDeformations.Window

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

variable {u : X → Fin n → ℝ} {r s : Fin n → ℝ} {P : ℝ}
    {A C L J : IsoMat n K}

def adjust (B : X → IsoMat n K) (x y : X) (A : IsoMat n K) := B x * A * (B y)⁻¹

omit [IsUltrametricDist K] in
theorem adjust_mul (B : X → IsoMat n K) (x y z : X) (A C : IsoMat n K) :
    adjust B x y A * adjust B y z C = adjust B x z (A*C) := by unfold adjust; group

omit [IsUltrametricDist K] in
theorem adjust_inv (B : X → IsoMat n K) (x y : X) (A : IsoMat n K) :
    (adjust B x y A)⁻¹ = adjust B y x A⁻¹ := by unfold adjust; group

def cf (n : ℕ) (K : Type) [NontriviallyNormedField K] :
    IsoMat n K →* IsoMat n (Series K) := Units.map (put K n).toMonoidHom

def decorate (B : X → IsoMat n K) (x y : X) (r s : Fin n → ℝ)
    (A : IsoMat n K) : IsoMat n (Series K) :=
  cf n K ((B x)⁻¹) * twistUnit r s (adjust B x y A) * cf n K (B y)

omit [IsUltrametricDist K] in
theorem decorate_one (B : X → IsoMat n K) (x : X) (r : Fin n → ℝ) :
    decorate B x x r r 1 = 1 := by
  rw [decorate,adjust,mul_one,mul_inv_cancel,twistUnit_one,mul_one,map_inv,inv_mul_cancel]

omit [IsUltrametricDist K] in
theorem decorate_inv (B : X → IsoMat n K) (x y : X) (r s : Fin n → ℝ) (A : IsoMat n K) :
    (decorate B x y r s A)⁻¹ = decorate B y x s r A⁻¹ := by
  have f : (twistUnit r s (adjust B x y A))⁻¹ = twistUnit s r (adjust B y x A⁻¹) := by
    rw [← adjust_inv]
    rfl
  rw [decorate,decorate,_root_.mul_inv_rev,_root_.mul_inv_rev,f,← map_inv,← map_inv,inv_inv,
    mul_assoc]

omit [IsUltrametricDist K] in
theorem decorate_frame (B : X → IsoMat n K) (x y : X) (r s : Fin n → ℝ) (A : IsoMat n K) :
    frame B x y (decorate B x y r s A) = twist r s (adjust B x y A).val := by
  have e : cf n K (B x) * decorate B x y r s A * cf n K ((B y)⁻¹) =
      twistUnit r s (adjust B x y A) := by
    rw [decorate,map_inv,map_inv]; group
  exact congrArg Units.val e

omit [IsUltrametricDist K] in
theorem decorate_value (B : X → IsoMat n K) (x y : X) (r s : Fin n → ℝ) (A : IsoMat n K) :
    value K n (decorate B x y r s A).val = A.val := by
  change value K n (put K n ((B x)⁻¹).val * twist r s (adjust B x y A).val *
    put K n (B y).val) = _
  rw [map_mul,map_mul,value_put,value_twist,value_put]
  exact congrArg Units.val (show (B x)⁻¹ * adjust B x y A * B y = A by unfold adjust; group)

def Displays (P a : ℝ) (p u : X → Fin n → ℝ) (B : X → IsoMat n K)
    (x y : X) (A : IsoMat n K) (U : IsoMat n (Series K)) : Prop :=
  ∃ r s, Window P a (p x) (p y) (u x) (u y) r s (adjust B x y A).val ∧
    U = decorate B x y r s A

namespace Displays
variable {t : X} {H : IsoMat n (Series K)}

omit [IsUltrametricDist K] in
theorem value_eq (h : Displays P a p u B x y A U) : value K n U.val = A.val := by
  obtain ⟨r,s,_,rfl⟩ := h
  exact decorate_value _ _ _ _ _ _

theorem direct (h : Displays P a p u B x y A U) :
    Cap (p x) (p y) (-a) (frame B x y U - principal P (u x) (u y) (adjust B x y A).val) := by
  obtain ⟨r,s,e,rfl⟩ := h
  rw [decorate_frame]
  exact e.diff

theorem via (h : Displays P a p u B x y A U) (g : Displays P a p u B y z C V) :
    Cap (p x) (p z) (-a) (frame B x z (U*V) - principal P (u x) (u z) (adjust B x z (A*C)).val) := by
  obtain ⟨r,s,e,rfl⟩ := h
  obtain ⟨m,t,f,rfl⟩ := g
  rw [← frame_mul _ _ y,decorate_frame,decorate_frame,← adjust_mul _ _ y,Units.val_mul]
  exact e.prod f

theorem triangle (h : Displays P a p u B x y A U) (g : Displays P a p u B y z C V)
    (d : Displays P a p u B x z L W) (e : A*C = L) :
    Error p B x z (-a) (U*V) W := by
  subst L
  simpa only [sub_sub_sub_cancel_right,Error] using (h.via g).sub d.direct

theorem square (h : Displays P a p u B x y A U) (g : Displays P a p u B y z C V)
    (f : Displays P a p u B x t J H) (d : Displays P a p u B t z L W)
    (e : A*C = J*L) : Error p B x z (-a) (U*V) (H*W) := by
  have left := h.via g
  rw [e] at left
  simpa only [sub_sub_sub_cancel_right,Error] using left.sub (f.via d)

end Displays
end Tilt
end SphereIntegrality
end
