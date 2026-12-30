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
public import LeanK6.SphereIntegrality.NormDeformations.Reframe
public import LeanK6.SphereIntegrality.NormDeformations.Bounds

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
variable {X K : Type} [NontriviallyNormedField K] {n : ℕ}

structure Marks (X K : Type) [NontriviallyNormedField K] (n : ℕ) where
  P : ℝ
  pos : 0 < P
  p : X → Fin n → ℝ
  B : X → IsoMat n K
  u : X → Fin n → ℝ

namespace Marks
variable {m : Marks X K n} {x y z : X} {A C J : IsoMat n K}
    {a θ l b : ℝ}

def send (m : Marks X K n) (x y : X) (A : IsoMat n K) : IsoMat n (Series K) :=
  decorate m.B x y (unwind m.pos (m.u x) ∘ m.u x) (unwind m.pos (m.u x) ∘ m.u y) A

theorem send_one (m : Marks X K n) (x : X) : m.send x x 1 = 1 := decorate_one _ _ _

theorem send_value (m : Marks X K n) (x y : X) (A : IsoMat n K) :
    value K n (m.send x y A).val = A.val := decorate_value _ _ _ _ _ _

def Rate (m : Marks X K n) (a θ : ℝ) (x y : X) (l : ℝ) (A : IsoMat n K) : Prop :=
  Cost m.P a θ l (m.p x) (m.p y) (m.u x) (m.u y) (adjust m.B x y A).val

def TwoWay (m : Marks X K n) (a θ : ℝ) (x y : X) (l : ℝ) (A : IsoMat n K) : Prop :=
  m.Rate a θ x y l A ∧ m.Rate a θ y x l A⁻¹

theorem Rate.mono (e : m.Rate a θ x y l A) (t : 0 ≤ θ) (h : l ≤ b) :
    m.Rate a θ x y b A := Cost.mono e t h

theorem TwoWay.mono (e : m.TwoWay a θ x y l A) (t : 0 ≤ θ) (h : l ≤ b) :
    m.TwoWay a θ x y b A := ⟨e.1.mono t h,e.2.mono t h⟩

theorem Rate.displays (e : m.Rate a θ x y l A) (small : l ≤ 1) :
    Displays m.P a m.p m.u m.B x y A (m.send x y A) :=
  ⟨_,_,Cost.window e m.pos small,rfl⟩

theorem TwoWay.range (e : m.TwoWay a θ x y l A) (a₀ : 0 ≤ a) (t : 0 ≤ θ*l) :
    Range m.p m.B θ x y l (m.send x y A) := by
  unfold send
  constructor
  · rw [decorate_frame]
    exact Cost.both e.1 m.pos a₀ t (m.u x) (fun j k => Opens.first m.pos (m.u x) j (m.u y k))
  · rw [decorate_inv,decorate_frame]
    exact Cost.both e.2 m.pos a₀ t (m.u x) (fun j k => (Opens.first m.pos (m.u x) k (m.u y j)).rev)

theorem TwoWay.reach (e : m.TwoWay a θ x y l 1) (a₀ : 0 ≤ a) (t : 0 ≤ θ*l) :
    Reach m.p m.B θ x y l (m.send x y 1) :=
  ⟨m.send_value x y 1,e.range a₀ t⟩

variable [IsUltrametricDist K]

theorem law (xy : m.Rate a θ x y 1 1) (yz : m.Rate a θ y z 1 1) (xz : m.Rate a θ x z 1 1) :
    Error m.p m.B x z (-a) (m.send x y 1 * m.send y z 1) (m.send x z 1) :=
  (xy.displays le_rfl).triangle (yz.displays le_rfl) (xz.displays le_rfl) (one_mul _)

theorem product (xy : m.Rate a θ x y 0 A) (yz : m.Rate a θ y z 0 C)
    (xz : m.Rate a θ x z 0 J) (e : A*C = J) :
    Error m.p m.B x z (-a) (m.send x z J) (m.send x y A * m.send y z C) := by
  have v := (xy.displays zero_le_one).triangle (yz.displays zero_le_one) (xz.displays zero_le_one) e
  rw [Error,← neg_sub]
  exact Cap.neg v

theorem commute {x' y' : X}
    (xx : m.TwoWay a θ x' x 0 A) (yy : m.TwoWay a θ y' y 0 A)
    (xy : m.Rate a θ x y 1 1) (xy' : m.Rate a θ x' y' 1 1) (a₀ : 0 ≤ a) :
    Error m.p m.B x' y' (-a) (m.send x' y' 1)
      (m.send x' x A * m.send x y 1 * (m.send y' y A)⁻¹) := by
  have e := (xy'.displays le_rfl).square (yy.1.displays zero_le_one)
    (xx.1.displays zero_le_one) (xy.displays le_rfl) (by rw [one_mul,mul_one])
  have r := yy.range a₀ (by rw [mul_zero])
  have inv : Range m.p m.B θ y y' 0 (m.send y' y A)⁻¹ := ⟨r.2,by rw [inv_inv]; exact r.1⟩
  have f := e.right inv
  rw [add_zero,mul_inv_cancel_right] at f
  exact f

end Marks
end Tilt
end SphereIntegrality
end
