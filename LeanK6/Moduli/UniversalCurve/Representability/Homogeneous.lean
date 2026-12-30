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

public import LeanK6.Moduli.UniversalCurve.Fibers.Field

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


structure Homogeneous (R : Type) [CommRing R] where
  num : R
  den : R
  coprime : IsCoprime num den

namespace Homogeneous

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable (p : Homogeneous R) {x y z : Homogeneous R}

def Agree (x y : Homogeneous R) : Prop := x.num * y.den = y.num * x.den

@[refl] theorem Agree.refl (x : Homogeneous R) : x.Agree x := rfl

@[symm] theorem Agree.symm (h : x.Agree y) : y.Agree x := Eq.symm h

theorem Agree.scale (h : x.Agree y) :
    ∃ z : Rˣ, y.num = z.val * x.num ∧ y.den = z.val * x.den :=
  Data.proportional x.coprime y.coprime h

@[trans] theorem Agree.trans (h : x.Agree y) (k : y.Agree z) : x.Agree z := by
  obtain ⟨u,v,w⟩ := k.scale
  rw [Agree,v,w,← mul_assoc,mul_comm _ u.val,mul_assoc,h,mul_assoc]

def push (f : R →+* S) : Homogeneous S :=
  ⟨f p.num,f p.den,p.coprime.map f⟩

theorem Agree.push (h : x.Agree y) (f : R →+* S) : (x.push f).Agree (y.push f) := by
  simp only [Agree,Homogeneous.push,← map_mul]
  exact congrArg f h

def affine (t : R) : Homogeneous R := ⟨t,1,isCoprime_one_right⟩

def infinity : Homogeneous R := ⟨1,0,isCoprime_one_left⟩

theorem agree_affine (u : R) : p.Agree (affine u) ↔ p.num = u * p.den := by
  rw [Agree,affine,mul_one]

theorem agree_infinity : p.Agree infinity ↔ p.den = 0 := by
  simp [Agree,infinity,eq_comm]

theorem go_affine {u : R} (h : p.Agree (affine u)) : IsUnit p.den := by
  obtain ⟨v,x,e⟩ := h.symm.scale
  rw [e,affine,mul_one]
  exact v.isUnit

theorem go_infinity (h : p.Agree infinity) : IsUnit p.num := by
  obtain ⟨v,x,e⟩ := h.symm.scale
  rw [x,infinity,mul_one]
  exact v.isUnit

theorem finite_or_infty (x : Homogeneous K) :
    (∃ t : K, x.Agree (affine t)) ∨ x.Agree infinity := by
  by_cases h : x.den = 0
  · exact .inr (x.agree_infinity.mpr h)
  exact .inl ⟨x.num / x.den,x.agree_affine _ |>.mpr (div_mul_cancel₀ _ h).symm⟩

theorem coprime_change (u v : R) (h : IsUnit (v-u)) :
    IsCoprime (u * p.den + (v-u) * p.num) p.den := by
  obtain ⟨a,b,hp⟩ := p.coprime
  exact ⟨a * ↑h.unit⁻¹, b - a * ↑h.unit⁻¹ * u,
    by linear_combination hp + a*p.num*h.val_inv_mul⟩

def classes (R : Type) [CommRing R] : Setoid (Homogeneous R) :=
  ⟨Agree,Agree.refl,Agree.symm,Agree.trans⟩

end Homogeneous

abbrev PLine (R : Type) [CommRing R] := Quotient (Homogeneous.classes R)

namespace PLine
variable {R S K : Type} [CommRing R] [CommRing S] [Field K]

def mk (z : Homogeneous R) : PLine R := Quotient.mk _ z

theorem eq {x y : Homogeneous R} : mk x = mk y ↔ x.Agree y := Quotient.eq

def affine (x : R) : PLine R := mk (Homogeneous.affine x)

def infinity : PLine R := mk Homogeneous.infinity

def map (f : R →+* S) : PLine R → PLine S :=
  Quotient.map (fun z => z.push f) (fun _ _ h => Homogeneous.Agree.push h f)

theorem map_affine (f : R →+* S) (x : R) : map f (affine x) = affine (f x) :=
  congrArg mk (show (Homogeneous.affine x).push f = Homogeneous.affine (f x) from by
    simp only [Homogeneous.affine,Homogeneous.push,map_one])

theorem map_infinity (f : R →+* S) : map f infinity = infinity :=
  congrArg mk (show Homogeneous.infinity.push f = Homogeneous.infinity from by
    simp only [Homogeneous.infinity,Homogeneous.push,map_one,map_zero])

theorem affine_injective : Function.Injective (affine (R:=R)) := by
  intro x y h
  change mk (Homogeneous.affine x) = mk (Homogeneous.affine y) at h
  simpa only [Homogeneous.Agree,Homogeneous.affine,mul_one] using eq.mp h

theorem affine_ne_infty [Nontrivial R] (u : R) : affine u ≠ infinity := by
  intro h
  exact one_ne_zero ((Homogeneous.affine u).agree_infinity.mp (eq.mp h))

theorem cases (x : PLine K) : (∃ u : K, x = affine u) ∨ x = infinity := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  rcases p.finite_or_infty with ⟨u,h⟩|h
  · exact .inl ⟨u,eq.mpr h⟩
  · exact .inr (eq.mpr h)

def coordinates (K : Type) [Field K] : Option K ≃ PLine K :=
  Equiv.ofBijective (fun u => Option.elim u infinity affine) (by
    constructor
    · rintro (_|x) (_|y) h
      · rfl
      · exact (affine_ne_infty y (Eq.symm h)).elim
      · exact (affine_ne_infty x h).elim
      · exact congrArg some (affine_injective h)
    · intro z
      rcases cases z with ⟨u,rfl⟩|rfl
      · exact ⟨some u,rfl⟩
      · exact ⟨none,rfl⟩)

end PLine

end LeanK6.Divisibility.RootAlgebra.Ratios
end
