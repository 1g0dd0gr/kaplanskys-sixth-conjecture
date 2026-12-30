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

public import LeanK6.Moduli.UniversalCurve.Representability.Triangle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
variable {d e : Data m R}

namespace Moving
variable (p : Moving d)

def entry : Option (Fin m) → Option (Fin m) → Option (Fin m) → R × R
  | some i, some k, some j => (d.num i k j, d.den i k j)
  | some i, none, some j => if i = j then (0,1) else (p.num i j,p.den i j)
  | some i, some k, none => if i = k then (0,1) else (p.den i k,p.num i k)
  | none, some k, some j => if k = j then (1,1) else (p.num k j,p.num k j - p.den k j)
  | some _, none, none => (1,1)
  | none, none, some _ => (0,1)
  | none, _, none => (0,1)

theorem entry_coprime (i k j : Option (Fin m)) :
    IsCoprime (p.entry i k j).1 (p.entry i k j).2 := by
  cases i <;> cases k <;> cases j <;> simp only [entry]
  · exact isCoprime_one_right
  · exact isCoprime_one_right
  · exact isCoprime_one_right
  · split
    · exact isCoprime_one_right
    next h =>
      obtain ⟨x,y,e⟩ := p.coprime h
      exact ⟨x+y,-y,by linear_combination e⟩
  · exact isCoprime_one_right
  · split
    · exact isCoprime_one_right
    next h => exact p.coprime h
  · split
    · exact isCoprime_one_right
    next h => exact (p.coprime h).symm
  · exact d.coprime _ _ _

theorem entry_diag (i k : Option (Fin m)) : (p.entry i k i).1 = 0 := by
  cases i <;> cases k <;> simp only [entry,ite_eq_left,d.diag]

theorem entry_zero (i j : Option (Fin m)) : (p.entry i i j).1 = 0 := by
  cases i <;> cases j <;> simp only [entry,ite_eq_left,d.zero]

theorem entry_one {i j : Option (Fin m)} (h : i ≠ j) :
    (p.entry i j j).1 = (p.entry i j j).2 := by
  cases i <;> cases j <;> simp only [entry,ite_eq_left,ne_eq,Option.some.injEq] at *
  · exact (h trivial).elim
  · exact d.one h

theorem product (h : i ≠ j) :
    p.num i j * p.num j i = (p.num i j - p.den i j) * (p.num j i - p.den j i) := by
  linear_combination -(p.swap h)

theorem entry_reciprocal {i k j : Option (Fin m)} (h : i ≠ j) (g : i ≠ k) :
    (p.entry i k j).1 * (p.entry i j k).1 =
      (p.entry i k j).2 * (p.entry i j k).2 := by
  cases i <;> cases j <;> cases k <;> simp only [entry,ne_eq,Option.some.injEq] at *
  all_goals try exact (h trivial).elim
  all_goals try exact (g trivial).elim
  · rename_i j k
    by_cases e : k = j
    · subst k; simp
    rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    exact p.product e
  · rw [ite_eq_right g,ite_eq_right g]
    exact mul_comm _ _
  · rw [ite_eq_right h,ite_eq_right h]
    exact mul_comm _ _
  · exact d.reciprocal h g

theorem entry_flip {i j : Option (Fin m)} (h : i ≠ j) (k : Option (Fin m)) :
    ((p.entry i k j).2 - (p.entry i k j).1) * (p.entry j k i).2 =
      (p.entry j k i).1 * (p.entry i k j).2 := by
  cases i <;> cases j <;> cases k <;> simp only [entry,ne_eq,Option.some.injEq] at *
  all_goals try exact (h trivial).elim
  · simp
  · rename_i j k
    by_cases e : k = j
    · subst k; simp
    rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    linear_combination p.swap e
  · simp
  · rename_i i k
    by_cases e : i = k
    · subst k; simp
    rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    exact (p.product e).symm.trans (mul_comm _ _)
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    exact p.swap h
  · exact d.flip h _

end Moving
end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
