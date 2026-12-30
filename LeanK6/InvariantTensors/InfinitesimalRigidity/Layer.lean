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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Differential

/-! # The two levels of a trivalent decomposition -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity

open Matrix
open scoped Kronecker

variable {I L k A : Type*} [Field k] [DecidableEq I] [Fintype I] [CommRing A]
    (n : L → ℕ) (u v : I → L)
abbrev Blocks (A : Type*) := ∀ l, Matrix (Fin (n l)) (Fin (n l)) A
abbrev Branch := Σ i, Fin (n (u i)) × Fin (n (v i))

def action (M : Blocks n A) : Matrix (Branch n u v) (Branch n u v) A :=
  blockDiagonal' (fun i => M (u i) ⊗ₖ M (v i))

def variation (M : Blocks n A) : Matrix (Branch n u v) (Branch n u v) A :=
  blockDiagonal' (fun i =>
    M (u i) ⊗ₖ (1 : Matrix (Fin (n (v i))) (Fin (n (v i))) A) +
    (1 : Matrix (Fin (n (u i))) (Fin (n (u i))) A) ⊗ₖ M (v i))

theorem action_mul (M N : Blocks n A) :
    action n u v (fun l => M l * N l) = action n u v M * action n u v N := by
  unfold action
  simp only [mul_kronecker_mul,blockDiagonal'_mul]

theorem action_one : action n u v (fun _ => (1 : Matrix _ _ A)) = 1 := by
  unfold action
  simp only [one_kronecker_one]
  exact blockDiagonal'_one

theorem action_inverse (M N : Blocks n A) (h : ∀ l, M l * N l = 1) :
    action n u v M * action n u v N = 1 := by
  rw [← action_mul,funext h,action_one]

theorem image_action (f : A →+* k) (M : Blocks n A) :
    (action n u v M).map f = action n u v (fun i => (M i).map f) := by
  unfold action
  rw [blockDiagonal'_map _ _ (map_zero f)]
  simp only [image_kronecker]

variable [Algebra k A] {φ : A →ₐ[k] k} {D : A →ₗ[k] k}

theorem differential (hd : DerivationRules φ D) (M : Blocks n A) (N : Blocks n k)
    (h : ∀ i, (M i).map φ * N i = 1) :
    (action n u v M).map D * action n u v N =
      variation n u v (fun i => (M i).map D * N i) := by
  unfold action variation
  rw [blockDiagonal'_map _ _ (map_zero D),← blockDiagonal'_mul]
  congr 1
  funext i
  rw [hd.kronecker,Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul,h,h]

/-- Differentiate on the left and right channels of the associator. -/
theorem infinitesimal_intertwining (u' v' : I → L)
    (hd : DerivationRules φ D) (M : Blocks n A) (N : Blocks n k)
    (h : ∀ i, (M i).map φ * N i = 1) (S : Matrix (Branch n u' v') (Branch n u v) k)
    (he : action n u' v' M * S.map (algebraMap k A) =
      S.map (algebraMap k A) * action n u v M)
    (hi : action n u' v' N * S = S * action n u v N) :
    let X : Blocks n k := fun i => (M i).map D * N i
    variation n u' v' X * S = S * variation n u v X := by
  have ht := hd.intertwine _ _ S _ _ he hi
  rw [differential n u' v' hd M N h,differential n u v hd M N h] at ht
  exact ht

end LeanK6.Rigidity
