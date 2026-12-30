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

public import LeanK6.Rigidity.StableArcs.ArcBase
public import LeanK6.Rigidity.Monodromy.Node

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

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open Geo Geo.SphericalChart ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open Geo.PointCollisions Geo.Rotate.Node Geo.Latitude Geo.Latitude.Ramification
open Polynomial
open NodeFamily
variable {α : Type*} (p : List α) (x : LocalSystems.Tests p)


def label (i : Fin p.length) : ℂ := ((route p x).labels i).val

theorem distinct {i j : Fin p.length} (h : i ≠ j) : label p x j - label p x i ≠ 0 := by
  intro e
  exact h ((route p x).labels.injective (Fin.ext (Nat.cast_injective (R := ℂ) (sub_eq_zero.mp e).symm)))

def delta : ℂ[X] := C Arc.scale.a.val * X

def position (i : Fin p.length) : ℂ[X] :=
  if moving p x i then C (label p x i) * delta else C (base p x i)

def factor (i j : Fin p.length) : ℂ[X] :=
  if i ≠ j ∧ ¬ (moving p x i ∧ moving p x j) then position p x j - position p x i else 1

def openLocus : ℂ[X] := ∏ i, ∏ j, factor p x i j

theorem delta_value (t : ℂ) : delta.eval t = NodeFamily.parameter t := by
  simp [delta,NodeFamily.parameter]

theorem position_value (t : ℂ) (i : Fin p.length) :
    (position p x i).eval t = place p x t i := by
  by_cases h : moving p x i
  · simp only [position,ite_eq_left h,eval_mul,delta_value,eval_C,label,inner p x h]
  · simp only [position,ite_eq_right h,eval_C,outer p x h]

variable {p x}

theorem at_zero (F : Smoothing p x) {i j : Fin p.length}
    (e : i ≠ j) (g : ¬ (moving p x i ∧ moving p x j)) : place p x 0 i ≠ place p x 0 j := by
  by_cases h : moving p x i <;> by_cases l : moving p x j
  · exact (g ⟨h,l⟩).elim
  · rw [inner p x h,parameter_zero,mul_zero,outer p x l]
    exact (base_ne p x l).symm
  · rw [inner p x l,parameter_zero,mul_zero,outer p x h]
    exact base_ne p x h
  rw [outer p x h,outer p x l]
  intro b
  exact e (F.labels 0 (by simp) (by rw [F.outside _ h,F.outside _ l,b]))

theorem factor_nonzero (F : Smoothing p x) (t : ℂ) (h : ‖t‖ ≤ 1) (i j : Fin p.length) :
    (factor p x i j).eval t ≠ 0 := by
  unfold factor
  split
  · rename_i g
    rw [eval_sub,position_value,position_value,sub_ne_zero]
    apply Ne.symm
    by_cases b : t = 0
    · subst t
      exact at_zero F g.1 g.2
    exact fun e => g.1 (NodeFamily.injective p x ⟨t,b,h⟩ e)
  · simp

theorem disk_inside (F : Smoothing p x) (t : ℂ) (h : ‖t‖ ≤ 1) :
    (openLocus p x).eval t ≠ 0 := by
  rw [openLocus,Polynomial.eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [Polynomial.eval_prod]
  exact prod_ne_zero_iff.mpr (fun j _ => factor_nonzero F t h i j)

variable (p x)

abbrev BaseRing := Parameter.Coord (openLocus p x)

def regular : ℂ[X] →+* BaseRing p x := algebraMap _ _

theorem invertible {i j : Fin p.length} (h : i ≠ j) (g : ¬ (moving p x i ∧ moving p x j)) :
    IsUnit (regular p x (position p x j) - regular p x (position p x i)) := by
  rw [← map_sub]
  apply Parameter.unit_factor
  have e : factor p x i j ∣ openLocus p x :=
    (dvd_prod_of_mem (factor p x i) (mem_univ j)).trans
      (dvd_prod_of_mem (fun i => ∏ j, factor p x i j) (mem_univ i))
  rwa [factor,ite_eq_left ⟨h,g⟩] at e

theorem constant_unit {z : ℂ} (h : z ≠ 0) : IsUnit (regular p x (C z)) :=
  ((isUnit_iff_ne_zero.mpr h).map (C : ℂ →+* ℂ[X])).map (regular p x)

def derivative (F : Smoothing p x) : (BaseRing p x)ˣ := (constant_unit p x F.simple.2).unit

theorem parameter_coordinate (F : Smoothing p x) :
    regular p x delta = ↑(derivative p x F) * regular p x X :=
  map_mul _ _ _

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
