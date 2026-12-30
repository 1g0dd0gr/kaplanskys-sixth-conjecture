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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.FamilyMap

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


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace ProjectiveLine

open Data.Moving

variable {R S : Type} [CommRing R] [CommRing S]

theorem two {i j k : Fin 2} (h : i ≠ j) (g : i ≠ k) : j = k := by omega

def standard (R : Type) [CommRing R] : Data 2 R where
  num i k j := if i ≠ j ∧ k = j then 1 else 0
  den _ _ _ := 1
  coprime _ _ _ := isCoprime_one_right
  diag _ _ := by simp
  zero _ _ := by simp
  one h := by simp [h]
  reciprocal h g := by
    cases two h g
    simp [h]
  flip := by
    intro i j h k
    have e : k = i ∨ k = j := by omega
    rcases e with rfl|rfl <;> simp [h,h.symm]
  chain := by
    intro i j a h g k
    cases two h g
    simp [h]

abbrev zeroOne : (0 : Fin 2) ≠ 1 := by decide

theorem eval_injective (d : Data 2 R) : Function.Injective
    (Components.eval (q:=d) zeroOne) := by
  intro u v h
  obtain ⟨p,rfl⟩ := Quotient.exists_rep u
  obtain ⟨q,rfl⟩ := Quotient.exists_rep v
  have e : p.num 0 1 * q.den 0 1 = q.num 0 1 * p.den 0 1 := PLine.eq.mp h
  apply point_eq.mpr
  intro i j g
  have l : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  obtain ⟨a,n,b⟩ := Data.proportional (p.coprime zeroOne) (q.coprime zeroOne) e
  have c : IsCoprime (p.den 0 1 - p.num 0 1) (p.den 0 1) := by
    obtain ⟨s,t,r⟩ := p.coprime zeroOne
    exact ⟨-s,s+t,by linear_combination r⟩
  obtain ⟨w,r,s⟩ := Data.proportional c (p.coprime zeroOne.symm) (p.swap zeroOne)
  have t := q.swap zeroOne
  rw [n,b] at t
  rw [r,s]
  apply a.isUnit.mul_right_inj.mp
  linear_combination w.val * t

def chart (d : Data 2 R) (p : Homogeneous R) : Data.Moving d where
  num i _ := if i = 0 then p.num else p.den - p.num
  den _ _ := p.den
  coprime := by
    intro i j h
    split
    · exact p.coprime
    obtain ⟨a,b,e⟩ := p.coprime
    exact ⟨-a,a+b,by linear_combination e⟩
  swap := by
    intro i j h
    have l : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  incidence := by
    intro i j a h g
    cases two h g
    rw [d.one h,mul_comm _ (d.den _ _ _)]

def coordinate (d : Data 2 R) : Data.Curve d ≃ PLine R :=
  Equiv.ofBijective (Components.eval zeroOne) ⟨eval_injective d,by
    intro z
    obtain ⟨p,rfl⟩ := Quotient.exists_rep z
    exact ⟨point (chart d p),rfl⟩⟩

theorem coordinate_map (d : Data 2 R) (f : R →+* S) (u : Data.Curve d) :
    coordinate (d.push f) (baseChange d f u) = PLine.map f (coordinate d u) :=
  Components.eval_map f u _

end ProjectiveLine

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
