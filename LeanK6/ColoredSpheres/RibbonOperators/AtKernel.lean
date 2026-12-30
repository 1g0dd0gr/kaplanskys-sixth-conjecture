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

public import LeanK6.ColoredSpheres.BarComplex.Localized
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # The residue kernel and trace lift commute with base change to the local ring -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Stalk
universe u v w
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] (m : Ideal R)
variable [m.IsMaximal] (r : R →ₐ[k] k) (hr : ∀ x, r x = 0 ↔ x ∈ m)
  (D : Type*) [CommRing D] [Algebra R D] [IsLocalization m.primeCompl D] [IsLocalRing D]

variable {F : Type*} [Ring F] [Algebra k F] (q : B →ₐ[k] F)
  (s : D →+* k) (p : D ⊗[R] B →+* F)
  (hp : ∀ a x, p (a ⊗ₜ[R] x) = s a • q x)
  (hs : ∀ a : D, ∀ x, p (a • x) = s a • p x)

include hp hs in
theorem point_kernel (hk : ∀ x, q x = 0 → x ∈ m • (⊤ : Submodule R B))
    (x : D ⊗[R] B) (hx : p x = 0) :
    x ∈ IsLocalRing.maximalIdeal D • (⊤ : Submodule D (D ⊗[R] B)) := by
  let W := IsLocalRing.maximalIdeal D • (⊤ : Submodule D (D ⊗[R] B))
  obtain ⟨⟨y,u⟩,hu⟩ := IsLocalizedModule.surj m.primeCompl (TensorProduct.mk R D B 1) x
  have hu' : algebraMap R D u • x = (1:D) ⊗ₜ[R] y := by
    rw [IsScalarTower.algebraMap_smul D]; exact hu
  have hy : q y = 0 := by
    have he := congrArg p hu'
    rw [hs,hx,smul_zero,hp,map_one,one_smul] at he
    exact he.symm
  have hb (b : B) (h : b ∈ m • (⊤ : Submodule R B)) : (1:D) ⊗ₜ[R] b ∈ W := by
    refine Submodule.smul_induction_on h ?_ ?_
    · intro a ha z _
      have ht : algebraMap R D a ∈ IsLocalRing.maximalIdeal D :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff D m a).mpr ha
      have hh : algebraMap R D a • ((1:D) ⊗ₜ[R] z) ∈ W :=
        Submodule.smul_mem_smul ht Submodule.mem_top
      rw [IsScalarTower.algebraMap_smul D,TensorProduct.smul_tmul',TensorProduct.smul_tmul] at hh
      exact hh
    · intro a b ha hb; rw [TensorProduct.tmul_add]; exact W.add_mem ha hb
  have h' := hb y (hk y hy)
  rw [← hu'] at h'
  obtain ⟨v,hv⟩ := (IsLocalization.map_units D u).exists_left_inv
  have hf := W.smul_mem v h'
  rw [← mul_smul,hv,one_smul] at hf
  exact hf

def localLinear (l : B →ₗ[R] R) : D ⊗[R] B →ₗ[D] D :=
  (TensorProduct.AlgebraTensorModule.rid R D D).toLinearMap.comp (l.baseChange D)

include hp in
theorem localLinear_trace
    (h : ∀ a, s (algebraMap R D a) = r a)
    (l : B →ₗ[R] R) (c : k) (hl : ∀ y, r (l y) = c * reg k F (q y))
    (z : D ⊗[R] B) : s (localLinear D l z) = c * reg k F (p z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw,mul_add]
  | tmul d y =>
    change s (l y • d) = _
    rw [Algebra.smul_def,map_mul,h,hl,hp,map_smul,smul_eq_mul,mul_assoc,mul_comm _ (s d)]

end Stalk
end LeanK6.ColoredSpheres.Braid


