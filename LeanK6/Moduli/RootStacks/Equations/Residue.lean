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

public import LeanK6.Moduli.RootStacks.Equations.AffineLaw
public import LeanK6.Moduli.RootStacks.Equations.Reciprocal
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {K : Type} [Field K]

open IsLocalRing Finset

namespace Special
variable (q : Coarse T K) (O : ValuationSubring K) {i j k a b : Fin m}


def domain (i j : Fin m) : Cluster m :=
  univ.filter (fun k => ∃ z : O, q.Reads i k j (algebraMap O K z))

def lift (i j k : Fin m) : O :=
  if h : k ∈ domain q O i j then (mem_filter.mp h).2.choose else 0

def screen (i j k : Fin m) : ResidueField O :=
  residue O (lift q O i j k)

theorem reads_lift (h : k ∈ domain q O i j) :
    q.Reads i k j (algebraMap O K (lift q O i j k)) := by
  rw [lift,dite_eq_left h]
  exact (mem_filter.mp h).2.choose_spec

theorem read_at {z : O} (h : q.Reads i k j (algebraMap O K z)) :
    k ∈ domain q O i j ∧ screen q O i j k = residue O z := by
  have t : k ∈ domain q O i j := mem_filter.mpr ⟨mem_univ _,z,h⟩
  exact ⟨t,congrArg (residue O) (Subtype.ext ((reads_lift q O t).unique h))⟩

variable [Algebra ℂ K]

theorem screen_zero (i j : Fin m) :
    i ∈ domain q O i j ∧ screen q O i j i = 0 := by
  simpa only [map_zero] using read_at q O (i:=i) (k:=i) (j:=j) (z:=0) (by
    rw [map_zero]; exact Coarse.Reads.zero q i j)

theorem screen_one (h : i ≠ j) :
    j ∈ domain q O i j ∧ screen q O i j j = 1 := by
  simpa only [map_one] using read_at q O (i:=i) (k:=j) (j:=j) (z:=1) (by
    rw [map_one]; exact Coarse.Reads.one q h)

theorem compose (h : i ≠ j) (g : a ≠ b) (ha : a ∈ domain q O i j)
    (hb : b ∈ domain q O i j) (hk : k ∈ domain q O a b) :
    k ∈ domain q O i j ∧ screen q O i j k =
      screen q O i j a + (screen q O i j b - screen q O i j a) * screen q O a b k := by
  have e := Coarse.Reads.compose h g (reads_lift q O ha) (reads_lift q O hb) (reads_lift q O hk)
  rw [← map_sub,← map_mul,← map_add] at e
  simpa only [screen,map_add,map_mul,map_sub] using read_at q O e

theorem rebase (h : i ≠ j) (ha : a ∈ domain q O i j) (hb : b ∈ domain q O i j)
    (d : screen q O i j a ≠ screen q O i j b) (hk : k ∈ domain q O i j) :
    k ∈ domain q O a b := by
  have g : a ≠ b := fun e => d (congrArg (screen q O i j) e)
  have unit : IsUnit (lift q O i j b - lift q O i j a) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact sub_ne_zero.mpr d.symm)
  let z : O := ↑unit.unit⁻¹
  have inv : algebraMap O K z * (algebraMap O K (lift q O i j b) -
      algebraMap O K (lift q O i j a)) = 1 := by
    rw [← map_sub,← map_mul,show z * _ = 1 from unit.val_inv_mul,map_one]
  have e := Coarse.Reads.rebase h g (reads_lift q O ha) (reads_lift q O hb) (reads_lift q O hk) inv
  rw [← map_sub,← map_mul] at e
  exact (read_at q O e).1

theorem comparable (h : i ≠ j) (g : i ≠ k) :
    k ∈ domain q O i j ∨ j ∈ domain q O i k := by
  have e := q.reciprocal h g
  by_cases z : q.den i k j = 0
  · have n : q.num i k j ≠ 0 := ((q.fraction_unit i k j).resolve_right fun u => u.ne_zero z).ne_zero
    rw [z,zero_mul] at e
    exact Or.inr (read_at q O (i:=i) (k:=j) (j:=k) (z:=0) (by
      rw [Coarse.Reads,map_zero,zero_mul];exact (mul_eq_zero.mp e).resolve_left n)).1
  obtain ⟨u,t⟩ := Coarse.Reads.of_unit (isUnit_iff_ne_zero.mpr z)
  by_cases a : u ∈ O
  · exact Or.inl (read_at q O (i:=i) (k:=k) (j:=j) (z:=⟨u,a⟩) t).1
  have n : u ≠ 0 := fun r => a (r ▸ O.zero_mem)
  have v : u⁻¹ ∈ O := (O.mem_or_inv_mem u).resolve_left a
  refine Or.inr (read_at q O (i:=i) (k:=j) (j:=k) (z:=⟨u⁻¹,v⟩) ?_).1
  change q.num i j k = u⁻¹ * q.den i j k
  rw [t,mul_comm u,mul_assoc] at e
  rw [← mul_left_cancel₀ z e,inv_mul_cancel_left₀ n]

end Special

end LeanK6.Divisibility.RootAlgebra
end
