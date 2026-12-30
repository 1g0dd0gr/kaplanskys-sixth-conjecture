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

public import LeanK6.ColoredSpheres.RelativeHomology.Pure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Normalized bar maps on unbalanced tensors, with left multiplication by the last letter
in the cyclic term.
-/
noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B]

def b₃ : Payload k B 3 →ₗ[k] Payload k B 2 :=
  (unpack k B 1).toLinearMap.comp ((boundary k B 2).comp (pack k B 2).toLinearMap)

def b₄ : Payload k B 4 →ₗ[k] Payload k B 3 :=
  (unpack k B 2).toLinearMap.comp ((boundary k B 3).comp (pack k B 3).toLinearMap)

variable {B}

theorem raw_pair (n : ℕ) (a b : B) (x : Payload k B n) :
    raw k B (n+1) (a ⊗ₜ[k] (b ⊗ₜ[k] x)) =
      (a*b) ⊗ₜ[k] x - a ⊗ₜ[k] raw k B n (b ⊗ₜ[k] x) := by
  rw [raw_succ, term_left]

theorem b₃_apply (e a b c : B) :
    b₃ k B (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
        (e*a) ⊗ₜ[k] (b ⊗ₜ[k] c)
      - e ⊗ₜ[k] ((a*b) ⊗ₜ[k] c)
      + e ⊗ₜ[k] (a ⊗ₜ[k] (b*c))
      - (c*e) ⊗ₜ[k] (a ⊗ₜ[k] b) := by
  change unpack k B 1 (boundary k B 2 (pack k B 2 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))))) = _
  rw [pack_sealed,seal_next,seal_next,seal_zero]
  erw [boundary_coeff k B 1,raw_pair k 2,raw_pair k 1,raw_pair k 0,raw_zero]
  simp only [tmul_sub,one_mul,mul_one,map_sub]
  erw [unpack₂,unpack₂,unpack₂,unpack₂]
  simp only [one_mul,mul_one]
  abel

theorem b₄_apply (e a b c d : B) :
    b₄ k B (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))) =
        (e*a) ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))
      - e ⊗ₜ[k] ((a*b) ⊗ₜ[k] (c ⊗ₜ[k] d))
      + e ⊗ₜ[k] (a ⊗ₜ[k] ((b*c) ⊗ₜ[k] d))
      - e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c*d)))
      + (d*e) ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c)) := by
  change unpack k B 2 (boundary k B 3 (pack k B 3 (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))))) = _
  rw [pack_sealed,seal_next,seal_next,seal_next,seal_zero]
  erw [boundary_coeff k B 2,raw_pair k 3,raw_pair k 2,raw_pair k 1,raw_pair k 0,raw_zero]
  simp only [tmul_sub,one_mul,mul_one,map_sub]
  erw [unpack₃,unpack₃,unpack₃,unpack₃,unpack₃]
  simp only [one_mul,mul_one]
  abel

end LeanK6.PeriodMaps.Unpack

