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

public import LeanK6.LinkInvariants.Colorings.Colorings

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400

namespace LeanK6.Divisibility.Colors
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon LeanK6.Statements LeanK6.Statements.Links
open Matrix
open scoped Kronecker

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {C : Type} {N : C → ℕ}

section Matrix
variable {X Y Z : Type} [Fintype X] [DecidableEq X]

theorem up_entry (A : Matrix Y X K) (B : Matrix Z X K) (y : Y) (z : Z) :
    ((A ⊗ₖ B) * Rep.up K X) (y,z) () = (A * Bᵀ) y z := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type,Rep.up,Rep.down,Matrix.one_apply]

theorem down_entry (A : Matrix X Y K) (B : Matrix X Z K) (y : Y) (z : Z) :
    (Rep.down K X * (A ⊗ₖ B)) () (y,z) = (Aᵀ * B) y z := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type,Rep.down,Matrix.one_apply]

end Matrix

variable {ρ : J ≃ₐ[K] SplitAlg K d} {P : ∀ c, J →ₐ[K] Matrix (Fin (N c)) (Fin (N c)) K}
    (S : ∀ c, Summands ρ (P c))
variable (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

theorem cup_sum (c : C) (o : Bool) (i j : (S c).copies.base) :
    (cups S c o i j).sum ρ T hs =
      ((show Matrix (Fin (d ((S c).color i))) (Fin (N c)) K from proj S (.strand c o) i) ⊗ₖ
       (show Matrix (Fin (d ((S c).color j))) (Fin (N c)) K from proj S (.strand c (!o)) j)) *
       Rep.up K (Fin (N c)) := by
  unfold cups
  split
  · next e =>
    subst j
    rw [Colorings.sum_one, Links.value]
    ext ⟨x,y⟩ ⟨⟩
    rw [up_entry]
    cases o
    · change _ = (((S c).inc i)ᵀ * ((S c).proj i)ᵀ) x y
      rw [← Matrix.transpose_mul,(S c).diag,Matrix.transpose_one]
      rfl
    · change _ = ((S c).proj i * (S c).inc i) x y
      rw [(S c).diag]
      rfl
  · next e =>
    rw [Colorings.sum_none]
    ext ⟨x,y⟩ ⟨⟩
    rw [up_entry]
    cases o
    · change _ = (((S c).inc i)ᵀ * ((S c).proj j)ᵀ) x y
      rw [← Matrix.transpose_mul,(S c).off j i (Ne.symm e),Matrix.transpose_zero]
      rfl
    · change _ = ((S c).proj i * (S c).inc j) x y
      rw [(S c).off i j e]
      rfl

theorem cap_sum (c : C) (o : Bool) (i j : (S c).copies.base) :
    (caps S c o i j).sum ρ T hs =
      Rep.down K (Fin (N c)) *
      ((show Matrix (Fin (N c)) (Fin (d ((S c).color i))) K from inc S (.strand c (!o)) i) ⊗ₖ
       (show Matrix (Fin (N c)) (Fin (d ((S c).color j))) K from inc S (.strand c o) j)) := by
  unfold caps
  split
  · next e =>
    subst j
    rw [Colorings.sum_one,Links.value]
    ext ⟨⟩ ⟨x,y⟩
    rw [down_entry]
    cases o
    · change _ = (((S c).inc i)ᵀ * ((S c).proj i)ᵀ) x y
      rw [← Matrix.transpose_mul,(S c).diag,Matrix.transpose_one]
      rfl
    · change _ = ((S c).proj i * (S c).inc i) x y
      rw [(S c).diag]
      rfl
  · next e =>
    rw [Colorings.sum_none]
    ext ⟨⟩ ⟨x,y⟩
    rw [down_entry]
    cases o
    · change _ = (((S c).inc i)ᵀ * ((S c).proj j)ᵀ) x y
      rw [← Matrix.transpose_mul,(S c).off j i (Ne.symm e),Matrix.transpose_zero]
      rfl
    · change _ = ((S c).proj i * (S c).inc j) x y
      rw [(S c).off i j e]
      rfl

end LeanK6.Divisibility.Colors
end
