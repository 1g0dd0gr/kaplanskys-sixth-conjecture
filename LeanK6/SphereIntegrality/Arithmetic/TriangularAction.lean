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

public import LeanK6.SphereIntegrality.Arithmetic.BoundedExtension

@[expose] public section

/-!
# The triangular representation of an infinitesimal deformation
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Prof
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 6100
set_option synthInstance.maxHeartbeats 42000

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]
    {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
    (τ : Γ →* End ℂ V) (b : Γ → End ℂ V) (db : Differential τ b)

include db in
theorem diff_one : b 1 = 0 := by
  have h := db 1 1
  rw [one_mul,map_one,mul_one,one_mul] at h
  exact add_left_cancel ((add_zero (b 1)).trans h) |>.symm

def block (db : Differential τ b) : Γ →* End ℂ (V × V) where
  toFun g := ((τ g).coprod (b g)).prod ((τ g).comp (LinearMap.snd ℂ V V))
  map_one' := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    simp [diff_one τ b db]
  map_mul' g h := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    simp [db g h,add_left_comm,add_comm]

theorem block_apply (g : Γ) (x y : V) :
    block τ b db g (x,y) = (τ g x + b g y, τ g y) := rfl

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
