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

public import LeanK6.ColoredSpheres.BarComplex.Composition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.2: regular trace and the Jacobson radical

For a finite-dimensional associative algebra over an algebraically closed
field of characteristic zero we prove the radical assertion by calculating
the regular trace along a composition series. The §3.3 local splitting is then deduced with a semisimple fiber.
-/
noncomputable section
open Module
namespace LeanK6.ColoredSpheres

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

variable [CharZero k]

theorem reg_idempotent_ne_zero (e : A) (hne : e ≠ 0) (he : e * e = e) :
    reg k A e ≠ 0 := by
  let f : Module.End k A := Algebra.lmul k A e
  have hu : f 1 = e := mul_one _
  haveI : Nontrivial (LinearMap.range f) :=
    ⟨⟨⟨e,1,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩
  have hid : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    ext ⟨v,w,hw⟩
    subst v
    change e * (e * w) = e * w
    rw [← mul_assoc,he]
  change LinearMap.trace k A ((LinearMap.range f).subtype.comp f.rangeRestrict) ≠ 0
  rw [LinearMap.trace_comp_comm',hid,LinearMap.trace_id]
  exact Nat.cast_ne_zero.mpr (finrank_pos_iff.mpr inferInstance).ne'

variable [IsAlgClosed k]

/-- The ordinary Jacobson radical is exactly the radical of the regular
trace pairing: along a composition series of the regular module the trace of
each simple block of the semisimple quotient has a positive multiplicity. -/
theorem jacobson_iff_reg (x : A) :
    x ∈ Ring.jacobson A ↔ ∀ y : A, reg k A (y * x) = 0 := by
  classical
  obtain ⟨n,d,P,m,hP,hk,hm,ht⟩ := Composition.regular_multiplicities k A
  constructor
  · intro hx y
    have h : P (y*x) = 0 := by rw [map_mul,(hk x).mpr hx,mul_zero]
    rw [ht,h]
    simp
  · intro hx
    apply (hk x).mp
    funext i
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro Y
    obtain ⟨y,hy⟩ := hP (Pi.single i Y)
    have h := hx y
    rw [ht,Finset.sum_eq_single i] at h
    · rw [map_mul,Pi.mul_apply,hy,Pi.single_eq_same] at h
      rw [Pi.zero_apply,mul_zero,Matrix.trace_zero]
      exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (hm i).ne')
    · intro j _ hj
      rw [map_mul,Pi.mul_apply,hy,Pi.single_eq_of_ne hj,zero_mul,Matrix.trace_zero,mul_zero]
    · simp

theorem semisimple_gram_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [IsSemisimpleRing A]
    (b : Basis ι k A) : (gram b).det ≠ 0 := by
  have row (u : ι → k) (i : ι) :
      (gram b).mulVec u i = reg k A (b i * b.equivFun.symm u) := by
    rw [Basis.equivFun_symm_apply, Finset.mul_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct, gram, Algebra.mul_smul_comm, map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply b.equivFun.symm.injective
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot,← IsSemisimpleRing.jacobson_eq_bot A, jacobson_iff_reg k]
  intro y
  have he (i : ι) : reg k A (b i * (b.equivFun.symm u - b.equivFun.symm v)) = 0 := by
    rw [mul_sub, map_sub, ← row, ← row, huv,sub_self]
  rw [← b.sum_repr y, Finset.sum_mul, map_sum]
  simp only [Algebra.smul_mul_assoc, map_smul, he, smul_zero, Finset.sum_const_zero]

section Lifting
variable {R B ι P F : Type*} [CommRing R] [IsLocalRing R] [Ring B] [Algebra R B]
  [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module R P]
  [Ring F] [Algebra k F] [IsSemisimpleRing F]

/-- The local algebra argument in §3.3 uses semisimplicity of the fiber,
a compatible basis, and a lift of the trace. -/
theorem localFreeSplitOfSemisimpleFiber [Module.Finite R B]
    (e : Basis ι R P) (q : P →ₗ[R] B) (l : B →ₗ[R] R)
    (r : R →+* k) (p : B →+* F) (b : Basis ι k F)
    (hr : ∀ x ∈ IsLocalRing.maximalIdeal R, r x = 0)
    (hp : ∀ (c : R) (x : B), p (c • x) = r c • p x)
    (hb : ∀ i, p (q (e i)) = b i)
    (hrsur : Function.Surjective r)
    (hk : ∀ x, p x = 0 → x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R B))
    (hl : ∃ c : k, c ≠ 0 ∧ ∀ x : B, r (l x) = c * reg k F (p x)) :
    Function.Bijective q ∧ Nonempty (SplitMul R B) := by
  haveI : Module.Finite k F := Module.Finite.of_basis b
  exact localFreeSplit e q l r p b hr hp hb hrsur hk hl (semisimple_gram_ne_zero k b)

end Lifting
end LeanK6.ColoredSpheres

