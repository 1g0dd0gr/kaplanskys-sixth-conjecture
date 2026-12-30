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

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Comparison of the local Euler factors after ramified pullback on a punctured curve
detects unipotent blocks as well as eigenvalue orders.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module
variable {Δ V : Type*} [Group Δ] [AddCommGroup V] [Module ℂ V]
  (ρ θ : Δ →* End ℂ V) (u f : Δ) {d : ℕ} (h : u * f = f * u^d)

def fixed := LinearMap.ker (ρ u - 1)

theorem mem_fixed (x : V) : x ∈ fixed ρ u ↔ ρ u x = x := by
  rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]

include h in
theorem fixed_stable (x : V) (hx : x ∈ fixed ρ u) : ρ f x ∈ fixed ρ u := by
  have r (m : ℕ) : ρ (u^m) x = x := by
    induction m with
    | zero => rw [pow_zero,map_one,Module.End.one_apply]
    | succ m ih => rw [pow_succ,map_mul,Module.End.mul_apply,(mem_fixed ρ u x).mp hx,ih]
  rw [mem_fixed,← Module.End.mul_apply,← map_mul,h,map_mul,Module.End.mul_apply,r]

def stalk (h : u * f = f * u^d) : End ℂ (fixed ρ u) :=
  (ρ f).restrict (fixed_stable ρ u f h)

variable [FiniteDimensional ℂ V]
theorem full_iff : finrank ℂ (fixed ρ u) = finrank ℂ V ↔ ρ u = 1 := by
  constructor
  · intro he
    ext x
    exact (mem_fixed ρ u x).mp (by rw [Submodule.eq_top_of_finrank_eq he]; trivial)
  · intro he
    rw [fixed,he,sub_self,LinearMap.ker_zero,finrank_top]

theorem local_power (eq : (stalk ρ u f h).charpoly = (stalk θ u f h).charpoly) :
    ρ u = 1 ↔ θ u = 1 := by
  have he := congrArg Polynomial.natDegree eq
  rw [LinearMap.charpoly_natDegree,LinearMap.charpoly_natDegree] at he
  rw [← full_iff,← full_iff,he]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
