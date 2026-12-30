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

public import LeanK6.Rigidity.StableArcs.ArcValues

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]


namespace Family
variable {P : Pattern m} (X : Family P R)

def num (i k j : Fin m) := if i = j then 0 else X.pair i k j * X.w j

def den (i k j : Fin m) := if i = j then 1 else X.pair i j k * X.w k

theorem den_unit (h : i ≠ j) (g : P.near i → P.near j → P.near k) :
    IsUnit (X.den i k j) := by
  rw [den,ite_eq_right h]
  exact (X.pair_unit h g).mul (X.finite _)

theorem reduced (i k j : Fin m) : IsCoprime (X.num i k j) (X.den i k j) := by
  by_cases h : i = j
  · rw [den,ite_eq_left h]
    exact ⟨0,1,by simp⟩
  by_cases g : P.near i ∧ P.near j ∧ ¬ P.near k
  · have u : IsUnit (X.num i k j) := by
      rw [num,ite_eq_right h]
      have e : i ≠ k := fun l => g.2.2 (l ▸ g.1)
      exact (X.pair_unit e (fun _ _ => g.2.1)).mul (X.finite _)
    exact ⟨↑u.unit⁻¹,0,by rw [u.val_inv_mul,zero_mul,add_zero]⟩
  have u := X.den_unit h (k := k) (fun l q => Classical.byContradiction fun z => g ⟨l,q,z⟩)
  exact ⟨0,↑u.unit⁻¹,by rw [u.val_inv_mul,zero_mul,zero_add]⟩

def ratios : Ratios.Data m R where
  num := X.num
  den := X.den
  coprime := X.reduced
  diag i k := by simp [num]
  zero i j := by simp [num,pair_diagonal]
  one h := by simp only [num,den,ite_eq_right h]
  reciprocal h g := by simp only [num,den,ite_eq_right h,ite_eq_right g]; ring
  flip {i j} h k := by
    simp only [num,den,ite_eq_right h,ite_eq_right h.symm]
    rw [pair_flip,pair_neg X i j k]; ring
  chain {i j a} h g k := by
    simp only [num,den,ite_eq_right h,ite_eq_right g]
    linear_combination X.w j * X.w a * X.w k * X.pair_chain i j a k

theorem fits : X.ratios.Fits P.chart := by
  intro i j h k hk
  exact X.den_unit h (fun a b => P.in_block.mp (P.joined h a b hk))

end Family

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
