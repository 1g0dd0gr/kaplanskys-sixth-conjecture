/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Augmentation of the semisimple quotient of the unitization.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Epimorphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

section Radical
variable (k : Type*) [Field k] {A : Type*} [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [Module.Finite k (Unitization k A)]

/-- The radical of k ⊕ A lies in A by nilpotence and the augmentation. -/
theorem radical_in_augmentation (x : Unitization k A)
    (hx : x ∈ Ring.jacobson (Unitization k A)) : Unitization.fstHom k A x = 0 := by
  have : IsArtinianRing (Unitization k A) := IsArtinianRing.of_finite k _
  obtain ⟨n,hn⟩ : IsNilpotent (Ring.jacobson (Unitization k A)) :=
    IsSemiprimaryRing.isNilpotent
  have h := Ideal.pow_mem_pow hx n
  rw [hn] at h
  have nil : IsNilpotent x := ⟨n,h⟩
  exact (nil.map (Unitization.fstHom k A)).eq_zero

end Radical

/-- Projection of the regular module onto the augmentation ideal in a
semisimple augmented J-module algebra. -/
theorem augmentation_projection {C : Type*} [Ring C] [Algebra k C]
    [CharZero k] [IsAlgClosed k] [IsSemisimpleRing J] [IsSemisimpleRing C] [Module.Finite k C]
    (σ : J →ₐ[k] Module.End k C) (hm : MultActionCompat σ)
    (hu : ∀ h, σ h 1 = counit (R:=k) h • 1)
    (hs : Function.Involutive (antipode k (A:=J)))
    (ε : C →ₐ[k] k) (he : ∀ h x, ε (σ h x) = counit (R:=k) h • ε x) :
    ∃ p : C →ₗ[k] C, (∀ x, ε (p x) = 0) ∧ (∀ x, ε x = 0 → p x = x) ∧
      (∀ x y, p (x*y) = p x * y) ∧ Equivariant σ σ p := by
  let M : RightAction σ σ :=
    ⟨LinearMap.mul k C, fun x => mul_one _, fun x a b => mul_assoc x a b, hm⟩
  let β := (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k J)
  have onto : Function.Surjective ε :=
    fun c => ⟨algebraMap k C c, by rw [AlgHom.commutes]; rfl⟩
  let N : RightAction σ β := by
    refine ⟨LinearMap.toSpanSingleton k (C →ₗ[k] k) ε.toLinearMap,?_,?_,?_⟩
    · intro x
      change x * ε 1 = x
      rw [map_one,mul_one]
    · intro x a b
      change x * ε a * ε b = x * ε (a*b)
      rw [map_mul,mul_assoc]
    · intro h x a
      obtain ⟨b,rfl⟩ := onto x
      change counit (R:=k) h • (ε b * ε a) = ∑ i ∈ (ℛ k h).index,
        (counit (R:=k) ((ℛ k h).left i) • ε b) * ε (σ ((ℛ k h).right i) a)
      rw [← map_mul,← he,hm,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul,he]
  obtain ⟨t,ht,htr,hte⟩ :=
    M.split_epi N hm hu hs ε.toLinearMap onto he fun x c => map_mul ε x c
  refine ⟨LinearMap.id - t.comp ε.toLinearMap,?_,?_,?_,?_⟩
  · intro x
    change ε (x - t (ε x)) = 0
    rw [map_sub,show ε (t (ε x)) = ε x from ht _,sub_self]
  · intro x hx
    change x - t (ε x) = x
    rw [hx,map_zero,sub_zero]
  · intro x y
    change x*y - t (ε (x*y)) = (x - t (ε x))*y
    rw [map_mul,sub_mul]
    exact congrArg (x*y - ·) (htr (ε x) y)
  · intro h x
    change σ h x - t (ε (σ h x)) = σ h (x - t (ε x))
    rw [he,map_sub]
    exact congrArg (σ h x - ·) (hte h (ε x))

end Divisibility.InvariantHomology
