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

public import LeanK6.ColoredSpheres.RibbonOperators.Torsion
public import LeanK6.ColoredSpheres.RelativeHomology.Ordered

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The ordered action and the colored quotient by twist powers. Scalar
monodromy becomes trivial on the dual endomorphism coefficient.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk
open LeanK6.ColoredSpheres.Braid OrderedPowers
variable {I : Type*} (p : List I) (r : ℕ)

abbrev H := DiskBraids.pure (DiskBraids.colored p)
abbrev ColoredRoot := DiskBraids.colored p ⧸ colored (LeanK6.ColoredSpheres.Braid.DiskBraids.turns p) r

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ψ : ColoredRoot p r →* Module.End K V)

abbrev doubled := Adjoint.dualAction (Adjoint.conjAction ψ)

end LeanK6.PeriodMaps.Sphere.ColoredDisk

namespace LeanK6.PeriodMaps.Sphere
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField ColoredDisk Constituent
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (p : List (Fin n))

def OrderedSemisimple : Prop :=
  ((ordinary (artinAction e T p)).pull (H p).subtype).SplitAction

end LeanK6.PeriodMaps.Sphere

namespace LeanK6.PeriodMaps.Outer
variable {K G E V I : Type*} [Field K] [Group G] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] {J : I → Type*} [∀ i, Group (J i)]

theorem conj_scalar (σ : G →* Module.End K V) (x : G) (a : K)
    (h : σ x = a • (1 : Module.End K V)) : Adjoint.conjAction σ x = 1 := by
  apply LinearMap.ext
  intro A
  have comm : σ x * A = A * σ x := by rw [h,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [Adjoint.conj_apply,comm,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  rfl

theorem dual_trivial (σ : G →* Module.End K E) (x : G) (h : σ x = 1) :
    Adjoint.dualAction σ x = 1 := by
  have hinv : σ x⁻¹ = 1 := by
    calc
      σ x⁻¹ = σ x⁻¹ * σ x := by rw [h,mul_one]
      _ = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro y
  change φ (σ x⁻¹ y) = φ y
  rw [hinv,Module.End.one_apply]

end LeanK6.PeriodMaps.Outer
