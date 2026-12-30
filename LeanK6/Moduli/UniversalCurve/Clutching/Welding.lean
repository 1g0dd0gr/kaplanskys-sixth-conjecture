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

public import LeanK6.Moduli.UniversalCurve.Clutching.Meeting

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


namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Data.Moving Components

variable {m r t s n a : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}
variable {x : Data t R} {y : Data s R} {z : Data n R}
variable {i j k b : Fin n}

variable (p : Data.Moving x) (q : Data.Moving y)

def pieces (J : Join t s n a) (i j : Fin n) : R × R :=
  if i ∈ run n a s ∧ j ∈ run n a s then
    (q.num (J.into i) (J.into j),q.den (J.into i) (J.into j))
  else (p.num (J.out i) (J.out j),p.den (J.out i) (J.out j))

theorem pieces_coprime (J : Join t s n a) (e : i ≠ j) :
    IsCoprime (pieces p q J i j).1 (pieces p q J i j).2 := by
  unfold pieces
  split
  next l => exact q.coprime (J.into_ne e l.1 l.2)
  next l => exact p.coprime (J.out_ne e l)

theorem pieces_swap (J : Join t s n a) (e : i ≠ j) :
    ((pieces p q J i j).2 - (pieces p q J i j).1) * (pieces p q J j i).2 =
      (pieces p q J j i).1 * (pieces p q J i j).2 := by
  unfold pieces
  by_cases h : i ∈ run n a s ∧ j ∈ run n a s
  · rw [ite_eq_left h,ite_eq_left h.symm]
    exact q.swap (J.into_ne e h.1 h.2)
  rw [ite_eq_right h,ite_eq_right (show ¬(j ∈ run n a s ∧ i ∈ run n a s) from fun l => h l.symm)]
  exact p.swap (J.out_ne e h)

theorem pieces_incidence (w : Weld J x y z) (u : Perpendicular J p q) (e : i ≠ j) (g : i ≠ k) :
    (pieces p q J i j).1 * z.den i k j * (pieces p q J i k).2 =
      z.num i k j * (pieces p q J i k).1 * (pieces p q J i j).2 := by
  unfold pieces
  by_cases h : i ∈ run n a s ∧ j ∈ run n a s
  · rw [ite_eq_left h]
    by_cases h' : i ∈ run n a s ∧ k ∈ run n a s
    · rw [ite_eq_left h']
      exact substitution (w.inside e h.1 h.2 h'.2).symm
        (q.incidence (J.into_ne e h.1 h.2) (J.into_ne g h'.1 h'.2))
    have hk : k ∉ run n a s := fun r => h' ⟨h.1,r⟩
    have l : J.out i = peg J := (out_eq J i).mpr h.1
    have a := J.out_ne g h'
    rw [l] at a
    rw [ite_eq_right h',w.pole e h.1 h.2 hk,mul_zero,zero_mul,l,mul_assoc,
      u a (J.into_ne e h.1 h.2),mul_zero]
  rw [ite_eq_right h]
  by_cases h' : i ∈ run n a s ∧ k ∈ run n a s
  · have l : J.out i = peg J := (out_eq J i).mpr h'.1
    have a := J.out_ne e h
    rw [l] at a
    rw [ite_eq_left h',w.duplicate_zero e h (J.out_same h'.2 h'.1),
      zero_mul,zero_mul,zero_mul,l,mul_right_comm,u a (J.into_ne g h'.1 h'.2),zero_mul]
  rw [ite_eq_right h']
  exact substitution (w.outside e h k).symm (p.incidence (J.out_ne e h) (J.out_ne g h'))

variable {p q}

def combine (w : Weld J x y z) (u : Perpendicular J p q) : Data.Moving z where
  num i j := (pieces p q J i j).1
  den i j := (pieces p q J i j).2
  coprime e := pieces_coprime p q J e
  swap e := pieces_swap p q J e
  incidence e g := pieces_incidence p q w u e g

theorem left_inverse (w : Weld J x y z) (u : Perpendicular J p q) :
    (w.select_left.project (combine w u)).Same p := by
  intro i j e
  simp only [Select.project,combine,pieces,ite_eq_right (not_both J e),out_choice]

theorem right_inverse (w : Weld J x y z) (u : Perpendicular J p q) :
    (w.select_right.project (combine w u)).Same q := by
  intro i j e
  simp only [Select.project,combine,pieces,inMap_mem,and_self,ite_true,in_choice]

theorem projected (w : Weld J x y z) (b : Data.Moving z) :
    Perpendicular J (w.select_left.project b) (w.select_right.project b) := by
  intro j e u v g
  have hu : J.out (inMap J u) = peg J := (out_eq J _).mpr (inMap_mem J u)
  have hj : outMap J j ∉ run n a s := by
    intro hj
    exact e (((out_eq J _).mpr hj).symm.trans (out_choice J j))
  have ne : inMap J u ≠ outMap J j := fun l => hj (l ▸ inMap_mem J u)
  have nc : ¬ (inMap J u ∈ run n a s ∧ outMap J j ∈ run n a s) := fun h => hj h.2
  have r := w.eval_out (point b) ne nc
  generalize_proofs h at r
  revert h r
  rw [hu,out_choice]
  intro h r
  obtain ⟨a,ha,_⟩ := (show (coordinate b ne).Agree
    (coordinate (w.select_left.project b) e) from PLine.eq.mp r).scale
  have s := b.project ne ((inMap J).injective.ne g)
    (w.duplicate_zero ne nc (J.out_same (inMap_mem J v) (inMap_mem J u)))
  rw [zero_mul,zero_mul] at s
  change (coordinate (w.select_left.project b) e).num * b.den (inMap J u) (inMap J v) = 0
  rw [ha,mul_assoc]
  change a.val * (b.num (inMap J u) (outMap J j) * b.den (inMap J u) (inMap J v)) = 0
  rw [s,mul_zero]

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
