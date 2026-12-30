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

public import LeanK6.Moduli.RootStacks.Ratios.FiniteValues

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
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data

structure Moving (d : Data m R) where
  num : Fin m → Fin m → R
  den : Fin m → Fin m → R
  coprime : ∀ {i j}, i ≠ j → IsCoprime (num i j) (den i j)
  swap : ∀ {i j}, i ≠ j →
    (den i j - num i j) * den j i = num j i * den i j
  incidence : ∀ {i j a}, i ≠ j → i ≠ a →
    num i j * d.den i a j * den i a = d.num i a j * num i a * den i j

namespace Moving

variable {d : Data m R}

def marked (d : Data m R) (k : Option (Fin m)) : Moving d :=
  match k with
  | some u => {
      num i j := d.num i u j
      den i j := d.den i u j
      coprime _ := d.coprime _ _ _
      swap h := d.flip h u
      incidence h g := d.chain h g u }
  | none => {
      num _ _ := 1
      den _ _ := 0
      coprime _ := isCoprime_one_left
      swap _ := by simp
      incidence _ _ := by simp }

def push (p : Moving d) (f : R →+* S) : Moving (d.push f) where
  num i j := f (p.num i j)
  den i j := f (p.den i j)
  coprime h := (p.coprime h).map f
  swap h := by simp only [← map_sub,← map_mul,p.swap h]
  incidence h g := by simp only [Data.push,← map_mul,p.incidence h g]

theorem push_marked (d : Data m R) (k : Option (Fin m)) (f : R →+* S) :
    (marked d k).push f = marked (d.push f) k := by
  cases k with
  | some => rfl
  | none => simp only [marked,push,map_one,map_zero]

def Same (p q : Moving d) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → p.num i j * q.den i j = q.num i j * p.den i j

variable {p q l : Moving d}

@[refl] theorem Same.refl (p : Moving d) : p.Same p := fun _ _ _ => rfl

@[symm] theorem Same.symm (h : p.Same q) : q.Same p := fun _ _ g => (h g).symm

theorem Same.scale (h : p.Same q) (g : i ≠ j) :
    ∃ z : Rˣ, q.num i j = z.val * p.num i j ∧ q.den i j = z.val * p.den i j :=
  proportional (p.coprime g) (q.coprime g) (h g)

@[trans] theorem Same.trans (h : p.Same q) (e : q.Same l) : p.Same l := by
  intro i j g
  obtain ⟨z,a,b⟩ := e.scale g
  rw [a,b,← mul_assoc,mul_comm _ z.val,mul_assoc,h g,mul_assoc]

theorem Same.push (h : p.Same q) (f : R →+* S) : (p.push f).Same (q.push f) := by
  intro i j g
  simp only [Moving.push,← map_mul,h g]

def classes (d : Data m R) : Setoid (Moving d) :=
  ⟨Same,Same.refl,Same.symm,Same.trans⟩

def AffineAt (p : Moving d) (i j : Fin m) (t : R) : Prop :=
  p.num i j = t * p.den i j

def ReciprocalAt (p : Moving d) (i j : Fin m) (t : R) : Prop :=
  p.den i j = t * p.num i j

theorem AffineAt.unit (h : p.AffineAt i j u) (e : i ≠ j) : IsUnit (p.den i j) := by
  obtain ⟨x,y,l⟩ := p.coprime e
  rw [h,← mul_assoc,← add_mul] at l
  exact IsUnit.of_mul_eq_one_right _ l

theorem ReciprocalAt.unit (h : p.ReciprocalAt i j u) (e : i ≠ j) : IsUnit (p.num i j) := by
  obtain ⟨x,y,l⟩ := p.coprime e
  rw [h,← mul_assoc,← add_mul] at l
  exact IsUnit.of_mul_eq_one_right _ l

theorem AffineAt.unique (g : i ≠ j) (h : p.AffineAt i j u) (e : p.AffineAt i j v) :
    u = v := (h.unit g).mul_left_inj.mp (h.symm.trans e)

theorem ReciprocalAt.unique (g : i ≠ j) (h : p.ReciprocalAt i j u) (e : p.ReciprocalAt i j v) :
    u = v := (h.unit g).mul_left_inj.mp (h.symm.trans e)

theorem disjoint [Nontrivial R] (hm : 2 ≤ m) (d : Data m R) {k l : Option (Fin m)}
    (h : (marked d k).Same (marked d l)) : k = l := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have aux (a : Fin m) (e : (marked d (some a)).Same (marked d none)) : False := by
    obtain ⟨b,g⟩ := exists_ne a
    have z := e (Ne.symm g)
    change d.num a a b * 0 = 1 * d.den a a b at z
    rw [mul_zero,one_mul] at z
    exact (Reads.zero d a b).unit.ne_zero z.symm
  rcases k with _|i <;> rcases l with _|j
  · rfl
  · exact (aux j h.symm).elim
  · exact (aux i h).elim
  by_contra ne
  have e : i ≠ j := fun f => ne (congrArg some f)
  have r := h e
  change d.num i i j * d.den i j j = d.num i j j * d.den i i j at r
  rw [d.zero,zero_mul,d.one e] at r
  exact ((Reads.one d e).unit.mul (Reads.zero d i j).unit).ne_zero r.symm

end Moving

abbrev Curve (d : Data m R) := Quotient (Moving.classes d)

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
