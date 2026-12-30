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

public import LeanK6.Rigidity.StableArcs.ArcJet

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


structure Marked (m : ℕ) where
  enough : 2 ≤ m
  point : Option (Fin m) → ℂ
  distinct : Function.Injective point

namespace Marked
variable (M : Marked m)

def chart : Tree m where
  vertices := {univ}
  point _ i := M.point (some i)
  stable := by
    intro S h
    rw [mem_singleton] at h
    subst S
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp
      (show 1 < (univ : Finset (Fin m)).card by rw [card_univ,Fintype.card_fin]; exact M.enough)
    exact ⟨_,hi,_,hj,M.distinct.ne (fun e => ne (Option.some.inj e))⟩
  separates i j ne := ⟨_,mem_singleton_self _,mem_univ _,mem_univ _,
    M.distinct.ne (fun e => ne (Option.some.inj e))⟩
  nested := by
    intro S T h g _ _ _
    rw [mem_singleton] at h g
    exact Or.inl (h.trans g.symm).subset
  constant := by
    intro S T h g l
    rw [mem_singleton] at h g
    exact False.elim (l.2 (g.trans h.symm).subset)

theorem off (D : Cut m) : D.val ∉ M.chart.vertices :=
  fun h => D.property.1 (mem_singleton.mp h)

def x (i : Fin m) := M.point (some i)

def w (i : Fin m) := M.x i - M.point none

theorem w_unit (i : Fin m) : IsUnit (M.w i) :=
  isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (M.distinct.ne (by simp)))

theorem gap_unit (h : i ≠ j) : IsUnit (M.x j - M.x i) :=
  isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (M.distinct.ne (fun e => h (Option.some.inj e.symm))))

def num (i k j : Fin m) : ℂ := if i = j then 0 else (M.x k - M.x i) * M.w j

def den (i k j : Fin m) : ℂ := if i = j then 1 else (M.x j - M.x i) * M.w k

theorem den_unit (i k j : Fin m) : IsUnit (M.den i k j) := by
  by_cases h : i = j
  · rw [den,ite_eq_left h]
    exact isUnit_one
  rw [den,ite_eq_right h]
  exact (M.gap_unit h).mul (M.w_unit k)

def ratios : Ratios.Data m ℂ where
  num := M.num
  den := M.den
  coprime i k j := ⟨0,↑(M.den_unit i k j).unit⁻¹,by
    rw [(M.den_unit i k j).val_inv_mul,zero_mul,zero_add]⟩
  diag i k := by simp [num]
  zero i j := by simp [num]
  one h := by simp only [num,den,ite_eq_right h]
  reciprocal h g := by simp only [num,den,ite_eq_right h,ite_eq_right g]; ring
  flip h k := by simp only [num,den,w,ite_eq_right h,ite_eq_right h.symm]; ring
  chain h g k := by simp only [num,den,ite_eq_right h,ite_eq_right g]; ring

theorem fits : M.ratios.Fits M.chart := fun i j _ k _ => M.den_unit i k j

theorem read_eq (h : i ≠ j) (k : Fin m) :
    M.ratios.read i k j * ((M.x j - M.x i) * M.w k) = (M.x k - M.x i) * M.w j := by
  have e : M.ratios.Reads i k j (M.ratios.read i k j) := Ratios.Data.reads (M.den_unit i k j)
  change M.num i k j = _ * M.den i k j at e
  rw [num,den,ite_eq_right h,ite_eq_right h] at e
  exact e.symm

def basis (z : Option (Fin m)) : Distance m := M.chart.marking M.enough z

def evalAt (d : Ratios.Data m ℂ) (z : Option (Fin m)) : ℂ :=
  z.elim 0 (fun k => d.read (M.basis (some k)).a k (M.basis (some k)).b)

theorem evalAt_eq {d : Ratios.Data m ℂ} (h : d.Rel M.ratios) (z : Option (Fin m)) :
    M.evalAt d z = M.evalAt M.ratios z := by
  rcases z with _|i
  · rfl
  · exact h.read _ _ _

end Marked

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
