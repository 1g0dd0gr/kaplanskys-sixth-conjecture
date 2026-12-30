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

public import LeanK6.Moduli.UniversalCurve.Deformations.SocleAxes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models.Socle

open Polynomial Windows.NodeAlgebra

variable {R A L : Type} [CommRing R] [CommRing A] [CommRing L] [Algebra R A]

theorem axis_injective (x : A) (ψ : A →ₐ[R] Localization.Away (X : R[X]))
    (e : ψ x = algebraMap R[X] _ X) : Function.Injective (aeval (R:=R) x) := by
  let F := Algebra.algHom R R[X] (Localization.Away (X : R[X]))
  have eq : ψ.comp (aeval x) = F := Polynomial.algHom_ext (by
    rw [AlgHom.comp_apply,aeval_X,e]
    rfl)
  have inj : Function.Injective F :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr X_mem_nonZeroDivisors)
  intro p q k
  apply inj
  rw [← eq,AlgHom.comp_apply,AlgHom.comp_apply,k]

theorem axis_pair (t : R) : ∃ y : Localization.Away (X : R[X]),
    algebraMap R[X] _ X * y = algebraMap R _ t := by
  refine ⟨IsLocalization.Away.invSelf (X : R[X]) * algebraMap R _ t,?_⟩
  rw [← mul_assoc,IsLocalization.Away.mul_invSelf,one_mul]

theorem high_injective (t : R) : Function.Injective (aeval (R:=R) (high t)) := by
  obtain ⟨y,e⟩ := axis_pair t
  exact axis_injective _ (atPair t _ y e) (at_high _ _ _ e)

theorem low_injective (t : R) : Function.Injective (aeval (R:=R) (low t)) := by
  obtain ⟨y,e⟩ := axis_pair t
  rw [mul_comm] at e
  exact axis_injective _ (atPair t y _ e) (at_low _ _ _ e)

theorem on_axis [IsLocalRing L] {φ : A →+* L} (h : Fractions φ)
    (locality : ∀ r : R, IsUnit (φ (algebraMap R A r)) → IsUnit r)
    (w : Supported (φ.comp (algebraMap R A))) (x : A) (hx : IsUnit (φ x))
    (inj : Function.Injective (aeval (R:=R) x)) (clears : ∀ b, Cleared R x b) :
    Common R := by
  let i : R[X] →+* A := (aeval x).toRingHom
  have den : Fractions (φ.comp i) := by
    apply h.extend
    · intro b
      obtain ⟨n,p,k⟩ := clears b
      refine ⟨p,X^n,?_,?_⟩
      · change IsUnit (φ (aeval x ((X : R[X]) ^ n)))
        rw [map_pow,aeval_X,map_pow]
        exact hx.pow n
      change b * aeval x ((X : R[X]) ^ n) = aeval x p
      rwa [map_pow,aeval_X]
    intro p e
    have eq : p = 0 := inj (e.trans (map_zero _).symm)
    exact ⟨1,by rw [map_one,map_one]; exact isUnit_one,by rw [eq,mul_zero]⟩
  apply line den
  · intro r
    change IsUnit (φ (aeval x (Polynomial.C r))) → _
    rw [aeval_C]
    exact locality r
  have eq : (φ.comp i).comp Polynomial.C = φ.comp (algebraMap R A) := by
    apply RingHom.ext
    intro r
    change φ (aeval x (Polynomial.C r)) = _
    rw [aeval_C]
    rfl
  exact eq.symm ▸ w

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
