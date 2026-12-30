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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RationalTree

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

namespace Contraction

open Finset
variable {m : ℕ} {K : Type} [Field K]
variable {T : Tree m} {i j k a b : Fin m} {S U : Cluster m}

structure Positions (T : Tree m) (K : Type) where
  z : Cluster m → Fin m → K
  different : ∀ {S i j}, T.Fork S i j → z S i ≠ z S j
  collapse : ∀ {S U}, S ∈ T.vertices → U ∈ T.vertices → S ⊂ U →
    ∀ {i j}, i ∈ S → j ∈ S → z U i = z U j

namespace Positions

variable (x : Positions T K)

def num (i k j : Fin m) : K :=
  if i = j then 0 else if k ∈ T.join i j then
    x.z (T.join i j) k - x.z (T.join i j) i else 1

def den (i k j : Fin m) : K :=
  if i = j then 1 else if k ∈ T.join i j then
    x.z (T.join i j) j - x.z (T.join i j) i else 0

theorem num_at (h : i ≠ j) (e : k ∈ T.join i j) :
    x.num i k j = x.z (T.join i j) k - x.z (T.join i j) i := by simp [num,h,e]

theorem den_at (h : i ≠ j) (e : k ∈ T.join i j) :
    x.den i k j = x.z (T.join i j) j - x.z (T.join i j) i := by simp [den,h,e]

theorem zero (i j : Fin m) : x.num i i j = 0 := by
  by_cases h : i = j
  · simp [num,h]
  rw [x.num_at h (T.fork h).left,sub_self]

theorem one (h : i ≠ j) : x.num i j j = x.den i j j := by
  rw [x.num_at h (T.fork h).right,x.den_at h (T.fork h).right]

theorem finite (h : i ≠ j) (e : k ∈ T.join i j) : x.den i k j ≠ 0 := by
  rw [x.den_at h e]
  exact sub_ne_zero.mpr (x.different (T.fork h)).symm

theorem absent (h : i ≠ j) (e : k ∉ T.join i j) : x.den i k j = 0 :=
  by simp [den,h,e]

theorem pair (i k j : Fin m) : IsCoprime (x.num i k j) (x.den i k j) := by
  by_cases h : i = j
  · simp [den,h]
  by_cases e : k ∈ T.join i j
  · exact ⟨0,(x.den i k j)⁻¹,by rw [zero_mul,zero_add,inv_mul_cancel₀ (x.finite h e)]⟩
  simp [num,h,e]

theorem flip (h : i ≠ j) (k : Fin m) :
    (x.den i k j - x.num i k j) * x.den j k i = x.num j k i * x.den i k j := by
  by_cases e : k ∈ T.join i j
  · simp only [den,num,ite_eq_right h,ite_eq_right h.symm,T.join_symm j i,ite_eq_left e]
    ring
  have g : k ∉ T.join j i := by rw [T.join_symm]; exact e
  rw [x.absent h e,x.absent h.symm g,mul_zero,mul_zero]

end Positions

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
