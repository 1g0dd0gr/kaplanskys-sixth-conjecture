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

public import LeanK6.Moduli.UniversalCurve.Components.Components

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


namespace Components
open Data.Field

variable {m : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable (d : Data m K) (f : K →+* R) {i j k a b : Fin m}

variable (V : Vtx d) (p : Homogeneous R)

def raw (i j : Fin m) : R × R :=
  if V.val ⊆ domain d i j then
    if V.val = domain d i j then
      (f (screen d i j (first V)) * p.den +
        (f (screen d i j (second V)) - f (screen d i j (first V))) * p.num,p.den)
    else (f (screen d i j (first V)),1)
  else (1,0)

theorem raw_self (e : V.val = domain d i j) :
    raw d f V p i j =
      (f (screen d i j (first V)) * p.den +
        (f (screen d i j (second V)) - f (screen d i j (first V))) * p.num,p.den) := by
  rw [raw,ite_eq_left e.subset,ite_eq_left e]

theorem raw_coordinate :
    raw d f V p (first V) (second V) = (p.num,p.den) := by
  rw [raw_self d f V p (coordinate_domain d V).symm,(screen_zero d _ _).2,
    (screen_one d (anchors V).ne).2,map_zero,map_one,zero_mul,sub_zero,one_mul,zero_add]

theorem raw_inside (l : V.val ⊂ domain d i j) :
    raw d f V p i j = (f (screen d i j (first V)),1) := by
  rw [raw,ite_eq_left l.1,ite_eq_right (ne_of_ssubset l)]

theorem raw_out (l : ¬ V.val ⊆ domain d i j) :
    raw d f V p i j = (1,0) := by
  rw [raw,ite_eq_right l]

theorem raw_coprime (h : i ≠ j) :
    IsCoprime (raw d f V p i j).1 (raw d f V p i j).2 := by
  by_cases l : V.val ⊆ domain d i j
  · by_cases el : V.val = domain d i j
    · rw [raw_self d f V p el]
      apply p.coprime_change
      rw [← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (separated d V h el).symm)).map f
    · rw [raw_inside d f V p (ssubset_of_subset_of_ne l el)]
      exact isCoprime_one_right
  · rw [raw_out d f V p l]
    exact isCoprime_one_left

theorem raw_swap (h : i ≠ j) :
    ((raw d f V p i j).2 - (raw d f V p i j).1) * (raw d f V p j i).2 =
      (raw d f V p j i).1 * (raw d f V p i j).2 := by
  have e := domain_symm d h
  by_cases l : V.val ⊆ domain d i j
  · by_cases el : V.val = domain d i j
    · rw [raw_self d f V p el,raw_self d f V p (el.trans e),
        flip d h (l (first_mem V)), flip d h (l (anchors V).right)]
      simp only [map_sub,map_one]
      ring
    · have t := ssubset_of_subset_of_ne l el
      rw [raw_inside d f V p t,raw_inside d f V p (e ▸ t),flip d h (l (first_mem V))]
      simp only [map_sub,map_one]
  · rw [raw_out d f V p l,raw_out d f V p (e ▸ l)]
    simp

theorem raw_vanish (h : i ≠ j) (g : i ≠ a) (l : domain d i a ⊂ domain d i j) :
    (raw d f V p i j).1 * (raw d f V p i a).2 = 0 := by
  by_cases t : V.val ⊆ domain d i a
  · have e := Data.Field.smaller d h g l (t (first_mem V))
    rw [raw_inside d f V p (Finset.ssubset_of_subset_of_ssubset t l)]
    simp only [e,(screen_zero d i j).2,map_zero,zero_mul]
  · rw [raw_out d f V p t]
    exact mul_zero _

theorem raw_incidence (h : i ≠ j) (g : i ≠ a) :
    (raw d f V p i j).1 * f (d.den i a j) * (raw d f V p i a).2 =
      f (d.num i a j) * (raw d f V p i a).1 * (raw d f V p i j).2 := by
  by_cases e : domain d i a = domain d i j
  · have r := Data.Field.finite d ((above d h g).mp e.subset)
    have eqn (k : Fin m) (t : k ∈ domain d i j) :
        screen d i j k = screen d i j a * screen d i a k :=
      (r.mul (Data.Field.finite d (e.symm ▸ t)) h g).read_eq
    by_cases l : V.val ⊆ domain d i j
    · rw [r,map_mul]
      by_cases el : V.val = domain d i j
      · rw [raw_self d f V p el,raw_self d f V p (el.trans e.symm),
          eqn _ (l (first_mem V)),eqn _ (l (anchors V).right),map_mul,map_mul]
        ring
      · have t := ssubset_of_subset_of_ne l el
        rw [raw_inside d f V p t,raw_inside d f V p (e.symm ▸ t),
          eqn _ (l (first_mem V)),map_mul]
        ring
    · rw [raw_out d f V p l,raw_out d f V p (e.symm ▸ l)]
      simp
  rcases (Data.Field.reconstruct d).nested (fork_domain d g).vertex (fork_domain d h).vertex
    (fork_domain d g).left (fork_domain d h).left with l|l
  · have t := ssubset_of_subset_of_ne l e
    rw [vanishes d h g t,map_zero,zero_mul,zero_mul,mul_comm _ (f _),mul_assoc,
      raw_vanish d f V p h g t,mul_zero]
  · have t := ssubset_of_subset_of_ne l (Ne.symm e)
    rw [pole d g h t,map_zero,mul_zero,zero_mul,mul_assoc,raw_vanish d f V p g h t,mul_zero]

def parametrization : Data.Moving (d.push f) where
  num i j := (raw d f V p i j).1
  den i j := (raw d f V p i j).2
  coprime h := raw_coprime d f V p h
  swap h := raw_swap d f V p h
  incidence h g := raw_incidence d f V p h g

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
