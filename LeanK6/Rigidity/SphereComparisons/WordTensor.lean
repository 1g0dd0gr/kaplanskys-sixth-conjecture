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

public import LeanK6.ColoredSpheres.RibbonOperators.Loops
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.TraceBounds.Diagonal

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators

open DiskBraids
set_option maxHeartbeats 300000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 5300
set_option linter.unusedSectionVars false

variable {k K J J' : Type*} [Field k] [Field K] [Ring J] [Ring J']
  [HopfAlgebra k J] [HopfAlgebra K J']
  {n : ℕ} {d : Fin n → ℕ}
  (σ : k →+* K) (e : J ≃ₐ[k] SplitAlg k d) (e' : J' ≃ₐ[K] SplitAlg K d)
  (T : Crossing k J) (T' : Crossing K J')

/-- Compatible pointwise ordinary structure on the paired split algebras.
The crossing is compared as a tensor, so choices of decomposed legs may differ. -/
structure WordChange where
  f : J →ₛₗ[σ] J'
  coord : ∀ z i a b, e' (f z) i a b = σ (e z i a b)
  co : ∀ z, TensorProduct.map f f (comul (R:=k) z) = comul (R:=K) (f z)
  eps : ∀ z, counit (R:=K) (f z) = σ (counit (R:=k) z)
  cross : TensorProduct.map f f T.raw = T'.raw

namespace WordChange

variable {σ e e' T T'} (D : WordChange σ e e' T T')

def scalar (σ : k →+* K) : k →ₛₗ[σ] K where
  toFun := σ
  map_add' := map_add σ
  map_smul' c x := map_mul σ c x

def point (σ : k →+* K) (i : Fin n) : (Fin (d i) → k) →ₛₗ[σ] (Fin (d i) → K) where
  toFun x j := σ (x j)
  map_add' x y := funext fun j => map_add σ (x j) (y j)
  map_smul' c x := funext fun j => map_mul σ c (x j)

def wordLift (σ : k →+* K) (e : J ≃ₐ[k] SplitAlg k d) (e' : J' ≃ₐ[K] SplitAlg K d) :
    ∀ p : List (Fin n), (word e p).X →ₛₗ[σ] (word e' p).X
  | [] => scalar σ
  | i::p => TensorProduct.map (point σ i) (wordLift σ e e' p)

local notation "transfer" => wordLift σ e e'

theorem transfer_tmul (p : List (Fin n)) (i : Fin n) (x : Fin (d i) → k) (y : (word e p).X) :
    transfer (i::p) (x ⊗ₜ[k] y) = point σ i x ⊗ₜ[K] transfer p y := rfl

theorem letter_action (i : Fin n) (z : J) (x : Fin (d i) → k) :
    point σ i (simple e i z x) = simple e' i (D.f z) (point σ i x) := by
  funext a
  change σ ((Matrix.toLinAlgEquiv' (e z i)) x a) =
    Matrix.toLinAlgEquiv' (e' (D.f z) i) (fun b => σ (x b)) a
  simp only [Matrix.toLinAlgEquiv'_apply,Matrix.mulVec, dotProduct,map_sum,map_mul,D.coord]

/-- The transported decomposition keeps the source index set. -/
theorem pair_repr {I X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (a : J' →ₐ[K] Module.End K X) (b : J' →ₐ[K] Module.End K Y)
    {g : J'} (r : Repr K g I) (x : X) (y : Y) :
    pair a b g (x ⊗ₜ[K] y) = ∑ i ∈ r.index, a (r.left i) x ⊗ₜ[K] b (r.right i) y := by
  rw [pair_eq, ← r.eq, map_sum, LinearMap.sum_apply]
  simp only [pairAction_tmul]

theorem word_action (p : List (Fin n)) (z : J) (x : (word e p).X) :
    transfer p ((word e p).act z x) = (word e' p).act (D.f z) (transfer p x) := by
  induction p generalizing z with
  | nil =>
    change k at x
    change σ (counit (R:=k) z * x) = counit (R:=K) (D.f z) * σ x
    rw [map_mul,D.eps]
  | cons i p ih =>
    change (Fin (d i) → k) ⊗[k] (word e p).X at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      let R := ℛ k z
      let S : Repr K (D.f z) (J × J) :=
        { index := R.index
          left := D.f ∘ R.left
          right := D.f ∘ R.right
          eq := by
            rw [← D.co z,← R.eq,map_sum]
            simp only [TensorProduct.map_tmul,Function.comp_apply] }
      change transfer (i::p) (pair (simple e i) (word e p).act z (x ⊗ₜ[k] y)) =
        pair (simple e' i) (word e' p).act (D.f z) (point σ i x ⊗ₜ[K] transfer p y)
      rw [pair_repr _ _ S, pair_apply _ _ R, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transfer_tmul (σ:=σ) (e:=e) (e':=e'),D.letter_action,ih] <;> rfl

end WordChange
end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
