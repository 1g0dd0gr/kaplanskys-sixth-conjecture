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

public import LeanK6.Rigidity.DiskTransport.Collapse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

def winding (j : ℤ) (t : I) : ℂ :=
  Complex.exp (j * (t:ℝ) * (2 * Real.pi * Complex.I))

def lift (r : ℕ) (j : ℤ) (t : I) : ℂ :=
  Complex.exp (j * (t:ℝ) * (2 * Real.pi * Complex.I / r))

theorem lift_start (r : ℕ) (j : ℤ) : lift r j 0 = 1 := by simp [lift]

theorem lift_end (r : ℕ) (j : ℤ) :
    lift r j 1 = ((turn r ^ (2*j) : ℂˣ) : ℂ) := by
  rw [Units.val_zpow_eq_zpow_val,turn,Units.val_mk0,← Complex.exp_intCast_mul]
  apply congrArg Complex.exp
  simp only [show ((1:I):ℝ) = 1 from rfl,Complex.ofReal_one]
  push_cast
  ring

theorem lift_power (r : ℕ) [NeZero r] (j : ℤ) (t : I) :
    lift r j t ^ r = winding j t := by
  rw [lift,← Complex.exp_natCast_mul]
  apply congrArg Complex.exp
  have h : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  field_simp

theorem lift_ne (r : ℕ) (j : ℤ) (t : I) : lift r j t ≠ 0 := Complex.exp_ne_zero _

theorem norm_lift (r : ℕ) (j : ℤ) (t : I) : ‖lift r j t‖ = 1 := by
  rw [show lift r j t = Complex.exp ((↑((j:ℝ) * (t:ℝ) * (2 * Real.pi / r)):ℂ) * Complex.I) from by
    unfold lift
    congr 1
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem lift_continuous (r : ℕ) (j : ℤ) : Continuous (lift r j) := by
  unfold lift
  fun_prop

variable {C : Tree m}

def Indices (a : C.Flags r) (j : C.Node → ℤ) : Prop :=
  ∀ V, turn r ^ (2 * j V) = (a.2 V).val

theorem indices (a : C.Flags r) : ∃ j, Indices a j := by
  choose j hj using fun V => phase_index (a.2 V)
  exact ⟨j,hj⟩

omit [NeZero r] in
theorem Indices.ends {a : C.Flags r} {j : C.Node → ℤ} (h : Indices a j) (V : C.Node) :
    lift r (j V) 1 = (a.2 V).val.val := by rw [lift_end,h V]

end LeanK6.Divisibility.RootForms.Collar
end
