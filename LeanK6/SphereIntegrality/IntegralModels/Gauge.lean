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

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Module

set_option autoImplicit false

variable {K S : Type*} [Field K] [CommRing S] [Algebra K S]
  {u v : Type*} [Fintype u] [Fintype v] [DecidableEq u] [DecidableEq v]

omit [Fintype u] [Fintype v] [DecidableEq u] [DecidableEq v] in
theorem split_range (B : (u → K) →ₗ[K] (v → K)) :
    ∃ P : (v → K) →ₗ[K] (u → K), ∀ x, B (P (B x)) = B x := by
  obtain ⟨Q,hQ⟩ := B.rangeRestrict.exists_rightInverse_of_surjective
    B.range_rangeRestrict
  obtain ⟨P,hP⟩ := Q.exists_extend
  refine ⟨P, fun x => ?_⟩
  have h : P (B x) = Q (B.rangeRestrict x) :=
    LinearMap.congr_fun hP (B.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hQ (B.rangeRestrict x))

def extendVec (S : Type*) [CommRing S] [Algebra K S] (B : (u → K) →ₗ[K] (v → K)) :
    (u → S) →ₗ[S] (v → S) :=
  ((LinearMap.toMatrix' B).map (algebraMap K S)).mulVecLin

omit [Fintype v] [DecidableEq v] in
theorem extendVec_eval (B : (u → K) →ₗ[K] (v → K)) (f : S →ₗ[K] K) (x : u → S) :
    f ∘ (extendVec S B x) = B (f ∘ x) := by
  ext i
  rw [← LinearMap.toMatrix'_mulVec B (f ∘ x)]
  change f ((_ *ᵥ x) i) = _
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, Matrix.map_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem lift_equation (e : S →ₐ[K] K) (D : (u → S) →ₗ[S] (u → S))
    (hd : ∀ x : u → S, e ∘ D x = e ∘ x) (a : u → K) :
    ∃ (x : u → S) (c : S), e ∘ x = a ∧ D x = c • (algebraMap K S ∘ a) := by
  let L := LinearMap.toMatrix' D
  have hL : L.map e = 1 := by
    ext i j
    change e (D (Pi.single j 1) i) = _
    have eq : e (D (Pi.single j 1) i) = e ((Pi.single j 1 : u → S) i) :=
      congrFun (hd (Pi.single j 1)) i
    rw [eq, Pi.single_apply, Matrix.one_apply]
    split <;> simp_all
  have hc : e L.det = 1 := by
    change e.toRingHom L.det = 1
    rw [RingHom.map_det]
    change (L.map e).det = 1
    rw [hL,det_one]
  let x := L.adjugate *ᵥ (algebraMap K S ∘ a)
  have hx : D x = L.det • (algebraMap K S ∘ a) := by
    rw [← LinearMap.toMatrix'_mulVec D x]
    change L *ᵥ L.adjugate *ᵥ _ = _
    rw [mulVec_mulVec,mul_adjugate,Matrix.smul_mulVec,one_mulVec]
  refine ⟨x,L.det,?_,hx⟩
  rw [← hd x,hx]
  ext i
  simp [hc]

theorem normalise (e : S →ₐ[K] K) (B : (u → K) →ₗ[K] (v → K))
    (C : (u → S) →ₗ[S] (v → S)) (hc : ∀ x : u → S, e ∘ C x = B (e ∘ x))
    (a : u → K) (ha : B a = 0) :
    ∃ x : u → S, e ∘ x = a ∧ ∀ f : S →ₗ[K] K,
      f ∘ C x ∈ LinearMap.range B → f ∘ C x = 0 := by
  obtain ⟨P,hP⟩ := split_range B
  let D := LinearMap.id + (extendVec S P).comp (C - extendVec S B)
  have formula (x : u → S) (f : S →ₗ[K] K) :
      f ∘ D x = f ∘ x + P (f ∘ C x - B (f ∘ x)) := by
    rw [← extendVec_eval B]
    have h : f ∘ (C x - extendVec S B x) = f ∘ C x - f ∘ extendVec S B x := by
      ext; simp
    rw [← h, ← extendVec_eval P]
    ext; simp [D]
  have hd (x : u → S) : e ∘ D x = e ∘ x := by
    change e.toLinearMap ∘ D x = e.toLinearMap ∘ x
    rw [formula]
    change e ∘ x + P (e ∘ C x - B (e ∘ x)) = e ∘ x
    rw [hc, sub_self, map_zero, add_zero]
  obtain ⟨x,c,hx,he⟩ := lift_equation e D hd a
  refine ⟨x,hx,fun f h => ?_⟩
  have eq : f ∘ D x = f c • a := by
    rw [he]
    ext i
    change f (c * algebraMap K S (a i)) = f c * a i
    rw [mul_comm, ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have r := congrArg B eq
  rw [formula,map_add,map_sub,map_sub,hP,map_smul,ha,smul_zero,
    add_sub_cancel] at r
  obtain ⟨y,hy⟩ := h
  rw [← hy,hP,hy] at r
  exact r

end SphereIntegrality
end
