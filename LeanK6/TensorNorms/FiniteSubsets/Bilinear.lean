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

public import LeanK6.TensorNorms.FiniteSubsets.Basis

/-! # Structural operations in the pulled-back bases -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust
open Module Matrix

variable {m n l : ℕ} {K X Y Z : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (A : Basis (Fin m) K X) (B : Basis (Fin n) K Y) (C : Basis (Fin l) K Z)
    (g : Change m K) (h : Change n K) (u : Change l K)

theorem changed_binary (F : X →ₗ[K] Y →ₗ[K] Z) (i : Fin m) (j : Fin n) (k : Fin l) :
    (changed C u).repr (F (changed A g i) (changed B h j)) k =
      ∑ r, ∑ s, (∑ w, u.mat true k w * C.repr (F (A r) (B s)) w) *
        (g.mat false r i * h.mat false s j) := by
  rw [← Basis.coord_apply]
  simp only [changed_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [Basis.coord_apply,changed_repr]
  ring

theorem changed_pair (F : X →ₗ[K] Y →ₗ[K] K) (i : Fin m) (j : Fin n) :
    F (changed A g i) (changed B h j) =
      ∑ r, ∑ s, F (A r) (B s) * (g.mat false r i * h.mat false s j) := by
  simp only [changed_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem changed_inverse (e : Y ≃ₗ[K] Dual K X) (a : K) (i : Fin m) (j : Fin n) :
    a * (changed B h).repr (e.symm ((changed A g).coord i)) j =
      ∑ r, ∑ s, (g.mat true i r * h.mat true j s) *
        (a * B.repr (e.symm (A.coord r)) s) := by
  rw [← Basis.coord_apply]
  simp only [changed_coord,map_sum,map_smul,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end LeanK6.Exhaust
