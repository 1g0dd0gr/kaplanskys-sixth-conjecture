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

public import LeanK6.Moduli.UniversalCurve.Representability.Position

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

theorem entry_chain {i j a : Option (Fin m)} (h : i ≠ j) (g : i ≠ a) (k : Option (Fin m)) :
    (p.entry i k j).1 * (p.entry i a j).2 * (p.entry i k a).2 =
      (p.entry i a j).1 * (p.entry i k a).1 * (p.entry i k j).2 := by
  by_cases s : i = k
  · subst k; rw [entry_zero,entry_zero,zero_mul,zero_mul,mul_zero,zero_mul]
  by_cases r : k = a
  · subst k; rw [entry_one _ g]; ring
  by_cases l : a = j
  · subst a; rw [entry_one _ h]; ring
  by_cases t : k = j
  · subst k; rw [entry_one _ h,entry_reciprocal _ h g]; ring
  cases i <;> cases j <;> cases a <;> cases k <;>
    simp only [entry,ne_eq,Option.some.injEq,not_true_eq_false] at *
  · rename_i j a k
    rw [ite_eq_right l,ite_eq_right r,ite_eq_right t,mul_assoc]
    exact p.triangle t r l
  · rename_i i a k
    rw [ite_eq_right g,ite_eq_right s]
    linear_combination p.incidence g s
  · rename_i i j k
    rw [ite_eq_right h,ite_eq_right s]
    linear_combination -(p.incidence h s)
  · rename_i i j a
    rw [ite_eq_right h,ite_eq_right g]
    exact p.incidence h g
  · exact d.chain h g _

def slot : Fin (m+1) → Option (Fin m) := Fin.cases none some

theorem slot_injective : Function.Injective (slot (m:=m)) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [slot,Fin.cases_zero,Fin.cases_succ,Option.some.injEq,Fin.succ_inj]
  all_goals simp

def augment : Data (m+1) R where
  num i k j := (p.entry (slot i) (slot k) (slot j)).1
  den i k j := (p.entry (slot i) (slot k) (slot j)).2
  coprime _ _ _ := p.entry_coprime _ _ _
  diag _ _ := p.entry_diag _ _
  zero _ _ := p.entry_zero _ _
  one h := p.entry_one (slot_injective.ne h)
  reciprocal h g := p.entry_reciprocal (slot_injective.ne h) (slot_injective.ne g)
  flip h _ := p.entry_flip (slot_injective.ne h) _
  chain h g _ := p.entry_chain (slot_injective.ne h) (slot_injective.ne g) _

theorem fresh_num (h : i ≠ j) : p.augment.num i.succ 0 j.succ = p.num i j := by
  change (p.entry (some i) none (some j)).1 = _
  rw [entry,ite_eq_right h]

theorem fresh_den (h : i ≠ j) : p.augment.den i.succ 0 j.succ = p.den i j := by
  change (p.entry (some i) none (some j)).2 = _
  rw [entry,ite_eq_right h]

end Moving
end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
