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

public import LeanK6.Moduli.UniversalCurve.Clutching.CutAxis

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

namespace CutAxis
variable (A : CutAxis J z)

include A in
theorem separate (hi : i ∈ run n a s) (hj : j ∉ run n a s) : i ≠ j :=
  A.chart.separated ((A.side _).mpr hi) (mt (A.side _).mp hj)

variable (h : A.chart.t = 0)
include h

theorem at_first (hi : i ∈ run n a s) (hj : j ∉ run n a s) : z.Reads A.chart.i i j 0 := by
  have e := A.chart.cross ((A.side _).mpr hi) (mt (A.side _).mp hj)
  rwa [h,zero_mul,mul_zero] at e

theorem at_zero (hi : i ∈ run n a s) (hk : k ∈ run n a s) (hj : j ∉ run n a s) :
    z.Reads i k j 0 := by
  have g := A.separate A.first hj
  have l := Data.Reads.rebase g (A.separate hi hj) (A.at_first h hi hj)
    (Data.Reads.one z g) (A.at_first h hk hj) (z:=1) (by rw [sub_zero,mul_one])
  rwa [sub_self,mul_zero] at l

theorem at_one (hi : i ∉ run n a s) (hk : k ∈ run n a s) (hj : j ∈ run n a s) :
    z.Reads i k j 1 := by
  have l := (A.at_zero h hj hk hi).flip (A.separate hj hi)
  rwa [sub_zero] at l

theorem at_pole (hi : i ∈ run n a s) (hk : k ∉ run n a s) (hj : j ∈ run n a s)
    (e : i ≠ j) : z.den i k j = 0 := by
  have g := A.at_zero h hi hj hk
  apply g.unit.mul_right_inj.mp
  rw [← z.reciprocal (A.separate hi hk) e,g,zero_mul,zero_mul,mul_zero]

theorem representative (_hi : i ≠ j) (g : ¬(i ∈ run n a s ∧ j ∈ run n a s)) :
    z.Reads i (outMap J (J.out i)) j 0 := by
  by_cases l : i ∈ run n a s
  · exact A.at_zero h l ((outMap_mem J i).mpr l) (fun r => g ⟨l,r⟩)
  rw [outMap_eq J l]
  exact Data.Reads.zero z _ _

theorem change_pair (e : i ≠ j) (g : ¬(i ∈ run n a s ∧ j ∈ run n a s)) (k : Fin n) :
    (datum z i k j).Agree (datum z (outMap J (J.out i)) k (outMap J (J.out j))) := by
  have l := A.representative h e g
  have r := (A.representative h e.symm (fun t => g t.symm)).flip e.symm
  rw [sub_zero] at r
  have p := (Data.Moving.marked z (some k)).change e ((outMap J).injective.ne (J.out_ne e g)) l r
  rwa [zero_mul,sub_zero,one_mul,zero_add] at p

theorem change_middle (e : i ≠ j) (g : ¬(i ∈ run n a s ∧ j ∈ run n a s))
    (hk : k ∈ run n a s) (hb : b ∈ run n a s) :
    (datum z i k j).Agree (datum z i b j) := by
  by_cases t : i ∈ run n a s
  · have out : j ∉ run n a s := fun a => g ⟨t,a⟩
    exact ((Homogeneous.agree_affine (datum z i k j) 0).mpr (A.at_zero h t hk out)).trans
      ((Homogeneous.agree_affine (datum z i b j) 0).mpr (A.at_zero h t hb out)).symm
  have l := A.at_one h t hk hb
  have q := z.chain e (A.separate hb t).symm k
  rw [l,one_mul,mul_right_comm (z.num i b j)] at q
  exact l.unit.mul_left_inj.mp q

theorem select_coords (e : i ≠ j) (g : ¬(i ∈ run n a s ∧ j ∈ run n a s)) (k : Fin n) :
    (datum z i k j).Agree
      (datum z (outMap J (J.out i)) (outMap J (J.out k)) (outMap J (J.out j))) := by
  by_cases l : k ∈ run n a s
  · exact (A.change_middle h e g l ((outMap_mem J _).mpr l)).trans (A.change_pair h e g _)
  rw [outMap_eq J l]
  exact A.change_pair h e g k

theorem extract (s₁ : Select (outMap J) z x) (s₂ : Select (inMap J) z y) : Weld J x y z := by
  intro i j e k
  unfold formula
  split
  next g =>
    split
    next hk =>
      have a := s₂ (J.into_ne e g.1 g.2) (J.into k)
      rwa [inMap_eq J g.1,inMap_eq J hk,inMap_eq J g.2] at a
    next hk => exact (Homogeneous.agree_infinity _).mpr (A.at_pole h g.1 hk g.2 e)
  next g => exact (A.select_coords h e g k).trans (s₁ (J.out_ne e g) (J.out k))

end CutAxis

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
