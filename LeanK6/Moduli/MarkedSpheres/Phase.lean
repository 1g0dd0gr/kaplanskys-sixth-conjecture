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

public import LeanK6.Moduli.MarkedSpheres.Component

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

abbrev Phase (r : ℕ) := ↥(rootsOfUnity r ℂ)

def gauge (m r : ℕ) : Subgroup (Fin m → Fin m → Phase r) where
  carrier := {g | ∀ i j, g i j = g j i}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb i j => by
    change a i j * b i j = a j i * b j i
    rw [ha i j,hb i j]
  inv_mem' := fun {a} ha i j => by
    change (a i j)⁻¹ = (a j i)⁻¹
    rw [ha i j]

abbrev Gauge (m r : ℕ) := ↥(gauge m r)

@[ext] theorem gauge_ext {g h : Gauge m r}
    (e : ∀ i j, (g.val i j).val = (h.val i j).val) : g = h :=
  Subtype.ext (funext fun i => funext fun j => Subtype.ext (e i j))

theorem gauge_pow (g : Gauge m r) : g ^ r = 1 := by
  apply gauge_ext
  intro i j
  change ((g.val i j).val ^ r : ℂˣ) = 1
  exact (mem_rootsOfUnity r _).mp (g.val i j).property

variable [NeZero r]

def exponent (x : Motion m) (i j : Fin m) : ℤ :=
  if i = j then 2 * (x.2 i).toAdd else total (windings m x.1.val).left.toAdd i j

theorem exponent_even (x : Motion m) (i j : Fin m) : Even (exponent x i j) := by
  by_cases h : i = j
  · rw [exponent,ite_eq_left h]
    exact even_two.mul_right _
  rw [exponent,ite_eq_right h,(honest_windings _).symm h,ordered_right x.1.property,inv_one]
  exact Iff.rfl

def phases (r : ℕ) [NeZero r] (m : ℕ) : Motion m →* Gauge m r where
  toFun x := ⟨fun i j => ⟨turn r ^ exponent x i j,(mem_rootsOfUnity' r _).mpr (by
    rw [turn_zpow,ite_eq_left (exponent_even x i j)])⟩,by
    intro i j
    refine Subtype.ext (congrArg (fun t : ℤ => turn r ^ t) ?_)
    by_cases h : i = j
    · rw [h]
    rw [exponent,exponent,ite_eq_right h,ite_eq_right (Ne.symm h),total_symm]⟩
  map_one' := by
    apply gauge_ext
    intro i j
    change turn r ^ exponent (1 : Motion m) i j = 1
    by_cases h : i = j
    · rw [exponent,ite_eq_left h]
      change turn r ^ (2 * (0 : ℤ)) = 1
      rw [mul_zero,zpow_zero]
    rw [exponent,ite_eq_right h,show ((1 : Motion m).1.val) = 1 from rfl,map_one]
    exact zpow_zero _
  map_mul' x y := by
    apply gauge_ext
    intro i j
    change turn r ^ exponent (x*y) i j = turn r ^ exponent x i j * turn r ^ exponent y i j
    rw [← zpow_add]
    apply congrArg
    by_cases h : i = j
    · simp only [exponent,ite_eq_left h,Prod.snd_mul,Pi.mul_apply,toAdd_mul,mul_add]
    simp only [exponent,ite_eq_right h,Prod.fst_mul,Subgroup.coe_mul,map_mul,total_mul,
      ordered_right x.1.property,inv_one,Equiv.Perm.one_apply]

def turns (m r : ℕ) [NeZero r] : Twisted m r →* Gauge m r :=
  Twisted.lift (phases r m) fun _ _ => gauge_pow _

theorem turns_mk (x : Motion m) : turns m r (QuotientGroup.mk' _ x) = phases r m x := rfl

theorem phase_index (u : Phase r) : ∃ k : ℤ, turn r ^ (2*k) = u.val := by
  obtain ⟨i,_,hi⟩ := (Complex.isPrimitiveRoot_exp r (NeZero.ne r)).eq_pow_of_pow_eq_one
    ((mem_rootsOfUnity' _ _).mp u.property)
  refine ⟨i,Units.ext ?_⟩
  rw [← hi,zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    zpow_natCast,Units.val_pow_eq_pow_val,turn,Units.val_mk0,← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring


theorem phases_onto : Function.Surjective (phases r m) := by
  intro g
  choose k hk using fun i j => phase_index (g.val i j)
  obtain ⟨b,hb,hw⟩ := exists_pure k
  let z : Torus.Wind (Fin m) := fun i => Multiplicative.ofAdd (k i i)
  let x : Motion m := (⟨b,hb⟩,z)
  have same (i j : Fin m) (h : i < j) : (phases r m x).val i j = g.val i j := by
    apply Subtype.ext
    change turn r ^ exponent x i j = _
    rw [exponent,ite_eq_right h.ne]
    exact (congrArg (fun n : ℤ => turn r ^ n) (hw i j h)).trans (hk i j)
  refine ⟨x,Subtype.ext (funext fun i => funext fun j => ?_)⟩
  rcases lt_trichotomy i j with h|h|h
  · exact same i j h
  · subst j
    refine Subtype.ext ?_
    change turn r ^ exponent x i i = _
    rw [exponent,ite_eq_left rfl]
    exact hk i i
  exact ((phases r m x).property i j).trans ((same j i h).trans (g.property j i))

theorem turns_onto : Function.Surjective (turns m r) := by
  intro g
  obtain ⟨x,h⟩ := phases_onto g
  exact ⟨QuotientGroup.mk' _ x,h⟩

end LeanK6.Divisibility.Moduli
end
