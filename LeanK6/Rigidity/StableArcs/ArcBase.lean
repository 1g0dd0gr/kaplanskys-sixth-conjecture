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

public import LeanK6.Rigidity.StableArcs.ArcModel
public import Mathlib.Analysis.Analytic.Polynomial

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


open Polynomial Topology Filter

namespace Parameter
variable {d f : ℂ[X]}

abbrev Coord (d : ℂ[X]) := Localization.Away d

def value (t : ℂ) (h : d.eval t ≠ 0) : Coord d →+* ℂ :=
  IsLocalization.Away.lift d (g := evalRingHom t) (isUnit_iff_ne_zero.mpr h)

theorem value_poly (t : ℂ) (h : d.eval t ≠ 0) (f : ℂ[X]) :
    value t h (algebraMap ℂ[X] (Coord d) f) = f.eval t :=
  IsLocalization.Away.lift_eq _ _ _

theorem unit_factor (h : f ∣ d) : IsUnit (algebraMap ℂ[X] (Coord d) f) := by
  have u : IsUnit (algebraMap ℂ[X] (Coord d) d) :=
    IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨g,hg⟩ := map_dvd (algebraMap ℂ[X] (Coord d)) h
  exact isUnit_of_mul_isUnit_left (hg ▸ u)

def read (v : Coord d) (t : ℂ) := if h : d.eval t ≠ 0 then value t h v else 0

theorem read_eq (v : Coord d) {t : ℂ} (h : d.eval t ≠ 0) :
    read v t = value t h v := dite_eq_left h

theorem analytic (v : Coord d) {t : ℂ} (h : d.eval t ≠ 0) : AnalyticAt ℂ (read v) t := by
  obtain ⟨⟨f,g⟩,e⟩ := IsLocalization.surj (Submonoid.powers d) v
  have a (p : ℂ[X]) : AnalyticAt ℂ (fun z => p.eval z) t :=
    AnalyticOnNhd.eval_polynomial p t (Set.mem_univ _)
  have u (z : ℂ) (l : d.eval z ≠ 0) : g.val.eval z ≠ 0 := by
    rw [← value_poly z l]
    exact ((IsLocalization.map_units (Coord d) g).map (value z l)).ne_zero
  apply ((a f).div (a g.val) (u t h)).congr
  filter_upwards [(a d).continuousAt.eventually_ne h] with z hz
  change f.eval z / g.val.eval z = read v z
  rw [read_eq v hz,div_eq_iff (u z hz)]
  have q := congrArg (value z hz) e.symm
  simp only [map_mul,value_poly] at q
  exact q

end Parameter

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
