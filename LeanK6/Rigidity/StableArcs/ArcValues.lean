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

public import LeanK6.Rigidity.StableArcs.ArcCut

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


structure Family (P : Pattern m) (R : Type) [CommRing R] where
  δ : R
  pole : R
  pos : Fin m → R
  inner : Fin m → R
  relation : ∀ i, P.near i → pos i = inner i * δ
  finite : ∀ i, IsUnit (pos i - pole)
  split : ∀ {i j}, i ≠ j → ¬ (P.near i ∧ P.near j) → IsUnit (pos j - pos i)
  separate : ∀ {i j}, i ≠ j → P.near i → P.near j → IsUnit (inner j - inner i)

namespace Family
variable {P : Pattern m} (X : Family P R)

def w (i : Fin m) := X.pos i - X.pole

def gap (i j : Fin m) :=
  if P.near i ∧ P.near j then X.inner j - X.inner i else X.pos j - X.pos i

def pair (i k j : Fin m) :=
  if P.near i ∧ P.near k ∧ ¬ P.near j then X.δ * X.gap i k else X.gap i k

theorem gap_unit (h : i ≠ j) : IsUnit (X.gap i j) := by
  rw [gap]
  split
  · rename_i g
    exact X.separate h g.1 g.2
  · exact X.split h (by assumption)

theorem pair_unit (h : i ≠ k) (g : P.near i → P.near k → P.near j) :
    IsUnit (X.pair i k j) := by
  rw [pair,ite_eq_right (fun q => q.2.2 (g q.1 q.2.1))]
  exact X.gap_unit h

theorem pair_inside (hi : P.near i) (hk : P.near k) (hj : P.near j) :
    X.pair i k j = X.inner k - X.inner i := by
  simp [pair,gap,hi,hk,hj]

theorem pair_outside (h : ¬ (P.near i ∧ P.near k ∧ P.near j)) :
    X.pair i k j = X.pos k - X.pos i := by
  by_cases g : P.near i ∧ P.near k
  · have l := fun a => h ⟨g.1,g.2,a⟩
    rw [pair,ite_eq_left ⟨g.1,g.2,l⟩,gap,ite_eq_left g,
      X.relation i g.1,X.relation k g.2]
    ring
  · rw [pair,ite_eq_right (fun e => g ⟨e.1,e.2.1⟩),gap,ite_eq_right g]

theorem pair_diagonal (i j : Fin m) : X.pair i i j = 0 := by
  simp [pair,gap]

theorem pair_flip (i j k : Fin m) :
    X.pair i j k * X.w k - X.pair i k j * X.w j = -(X.pair j k i * X.w i) := by
  by_cases g : P.near i ∧ P.near j ∧ P.near k
  · rcases g with ⟨a,b,c⟩
    rw [X.pair_inside a b c,X.pair_inside a c b,X.pair_inside b c a]
    simp only [w,X.relation i a,X.relation j b,X.relation k c]
    ring
  rw [X.pair_outside g,X.pair_outside (fun h => g ⟨h.1,h.2.2,h.2.1⟩),
      X.pair_outside (fun h => g ⟨h.2.2,h.1,h.2.1⟩)]
  unfold w
  ring

theorem pair_neg (i j k : Fin m) : X.pair j i k = -X.pair i j k := by
  by_cases g : P.near i ∧ P.near j ∧ P.near k
  · rcases g with ⟨a,b,c⟩
    rw [X.pair_inside a b c,X.pair_inside b a c,neg_sub]
  rw [X.pair_outside g,X.pair_outside (fun h => g ⟨h.2.1,h.1,h.2.2⟩),neg_sub]

theorem pair_chain (i j a k : Fin m) :
    X.pair i k j * X.pair i j a * X.pair i a k =
    X.pair i a j * X.pair i k a * X.pair i j k := by
  by_cases h : P.near i
  · by_cases l : P.near j <;> by_cases g : P.near a <;> by_cases b : P.near k <;>
      simp only [pair,h,l,g,b,true_and,false_and,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false] <;> ring
  · simp [pair,h,mul_comm,mul_left_comm]

end Family

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
