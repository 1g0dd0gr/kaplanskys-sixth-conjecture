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

public import LeanK6.Moduli.UniversalCurve.Representability.AtBranch
public import LeanK6.Moduli.RootStacks.Equations.SewFactors
public import LeanK6.Moduli.RootStacks.Equations.Separation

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

def peg (J : Join t s n a) : Fin t := ⟨a,J.mark⟩

def datum (q : Data m R) (i k j : Fin m) : Homogeneous R :=
  ⟨q.num i k j,q.den i k j,q.coprime i k j⟩

def formula (J : Join t s n a) (x : Data t R) (y : Data s R) (i k j : Fin n) :
    Homogeneous R :=
  if i ∈ run n a s ∧ j ∈ run n a s then
    if k ∈ run n a s then datum y (J.into i) (J.into k) (J.into j)
    else Homogeneous.infinity
  else datum x (J.out i) (J.out k) (J.out j)

def Weld (J : Join t s n a) (x : Data t R) (y : Data s R) (z : Data n R) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ k, (datum z i k j).Agree (formula J x y i k j)

theorem formula_push (J : Join t s n a) (x : Data t R) (y : Data s R) (f : R →+* S) (i k j : Fin n) :
    (formula J x y i k j).push f = formula J (x.push f) (y.push f) i k j := by
  unfold formula
  split_ifs <;> first | rfl | simp only [Homogeneous.infinity,Homogeneous.push,map_one,map_zero]

theorem Weld.push (h : Weld J x y z) (f : R →+* S) :
    Weld J (x.push f) (y.push f) (z.push f) := by
  intro i j e k
  rw [← formula_push]
  exact (h e k).push f

theorem of_detection [Algebra ℂ R] (d : Detected R)
    (h : ∀ f : R →+* ℂ, Weld J (x.push f) (y.push f) (z.push f)) : Weld J x y z := by
  intro i j e k
  unfold Homogeneous.Agree
  apply d.equal
  intro f
  rw [map_mul,map_mul]
  have l := h f e k
  rw [← formula_push] at l
  exact l

theorem from_complex (h : Grafted J C D G) (u : Coarse C ℂ) (v : Coarse D ℂ) :
    Weld J (Data.coordinates u) (Data.coordinates v) (Data.coordinates (Sew.weld h u v)) := by
  intro i j e k
  apply cross_eq
  change quot ((Sew.weld h u v).fraction i k j).1 ((Sew.weld h u v).fraction i k j).2 = _
  rw [← Coarse.fraction_complex,Sew.weld_complex,clutch_coords,Join.ratio,formula]
  split_ifs with g l
  · exact Coarse.fraction_complex _ _ _ _
  · simp [Homogeneous.infinity,quot]
  · exact Coarse.fraction_complex _ _ _ _

theorem from_chart [Algebra ℂ R] (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    Weld J (Data.coordinates u) (Data.coordinates v) (Data.coordinates (Sew.weld h u v)) := by
  obtain ⟨A,_,_,d,b,c,f,rfl,rfl⟩ := Sew.generic_pair u v
  rw [← Sew.weld_map,← Data.coordinates_push,← Data.coordinates_push,← Data.coordinates_push]
  apply Weld.push
  apply of_detection d
  intro g
  rw [Data.coordinates_push,Data.coordinates_push,Data.coordinates_push,Sew.weld_map]
  exact from_complex h _ _

namespace Weld
variable (h : Weld J x y z)
include h

theorem inside (e : i ≠ j) (hi : i ∈ run n a s) (hj : j ∈ run n a s) (hk : k ∈ run n a s) :
    (datum z i k j).Agree (datum y (J.into i) (J.into k) (J.into j)) := by
  have l := h e k
  rwa [formula,ite_eq_left ⟨hi,hj⟩,ite_eq_left hk] at l

theorem outside (e : i ≠ j) (g : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) (k : Fin n) :
    (datum z i k j).Agree (datum x (J.out i) (J.out k) (J.out j)) := by
  have l := h e k
  rwa [formula,ite_eq_right g] at l

theorem pole (e : i ≠ j) (hi : i ∈ run n a s) (hj : j ∈ run n a s) (hk : k ∉ run n a s) :
    z.den i k j = 0 := by
  have l := h e k
  rw [formula,ite_eq_left ⟨hi,hj⟩,ite_eq_right hk] at l
  exact ((datum z i k j).agree_infinity).mp l

end Weld

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
