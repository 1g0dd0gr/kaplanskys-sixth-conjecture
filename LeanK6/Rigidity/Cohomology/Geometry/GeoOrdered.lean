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

public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The ordered configuration space of the affine line. Its intersection
with any complex line through two configurations omits only finitely many
parameters. This works in every degree, including zero and one. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

variable {m : ℕ}

def configurations (m : ℕ) : Set (Fin m → ℂ) := {z | Function.Injective z}

abbrev Conf (m : ℕ) := ↥(configurations m)

theorem configurations_open (m : ℕ) : IsOpen (configurations m) := by
  let P := {p : Fin m × Fin m // p.1 ≠ p.2}
  have h : configurations m = ⋂ p : P, {z | z p.val.1 ≠ z p.val.2} := by
    ext z
    rw [mem_iInter]
    exact ⟨fun hz p => fun he => p.property (hz he), fun hz i j he => by
      by_contra h
      exact hz ⟨(i,j),h⟩ he⟩
  rw [h]
  exact isOpen_iInter_of_finite (fun p =>
    isOpen_ne_fun (continuous_apply p.val.1) (continuous_apply p.val.2))

def origin (m : ℕ) : Conf m :=
  ⟨fun i => ⟨(i.val : ℝ),(i.val : ℝ)⟩,fun _ _ h =>
    Fin.ext (Nat.cast_injective (R:=ℝ) (congrArg Complex.re h))⟩

def line (x y : Conf m) (z : ℂ) (i : Fin m) := x.val i + z * (y.val i - x.val i)

theorem line_cont (x y : Conf m) : Continuous (line x y) := by
  unfold line
  fun_prop

@[simp] theorem line_zero (x y : Conf m) : line x y 0 = x.val := by ext; simp [line]
@[simp] theorem line_one (x y : Conf m) : line x y 1 = y.val := by ext; simp [line]

theorem line_bad (x y : Conf m) :
    {z | line x y z ∉ configurations m}.Finite := by
  let w : Fin m × Fin m → ℂ := fun p => (x.val p.2 - x.val p.1) /
    ((y.val p.1 - x.val p.1) - (y.val p.2 - x.val p.2))
  apply (Set.finite_range w).subset
  intro z hz
  change ¬ Function.Injective (line x y z) at hz
  unfold Function.Injective at hz
  push Not at hz
  obtain ⟨i,j,eq,ne⟩ := hz
  unfold line at eq
  have t : z * ((y.val i - x.val i) - (y.val j - x.val j)) = x.val j - x.val i := by
    rw [mul_sub]
    linear_combination eq
  refine ⟨(i,j),?_⟩
  apply (div_eq_iff ?_).mpr t.symm
  change (y.val i - x.val i) - (y.val j - x.val j) ≠ 0
  intro h
  rw [h,mul_zero] at t
  exact ne (x.property (sub_eq_zero.mp t.symm).symm)

theorem joined (x y : Conf m) : Joined x y := by
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hj := (line_bad x y).countable.isPathConnected_compl_of_one_lt_rank hr
  have good (z : ℂ) : z ∈ {z | line x y z ∉ configurations m}ᶜ ↔ line x y z ∈ configurations m :=
    not_not
  have P := hj.joinedIn 0 ((good 0).mpr (by rw [line_zero]; exact x.property))
    1 ((good 1).mpr (by rw [line_one]; exact y.property))
  exact ⟨{
    toFun := fun t => ⟨line x y (P.somePath t),(good _).mp (P.somePath_mem t)⟩
    continuous_toFun := ((line_cont x y).comp P.somePath.continuous).subtype_mk _
    source' := Subtype.ext (by simp)
    target' := Subtype.ext (by simp) }⟩

instance (m : ℕ) : PathConnectedSpace (Conf m) := ⟨⟨origin m⟩,joined⟩

end LeanK6.PeriodMaps.Sphere.Geo
