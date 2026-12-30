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

public import LeanK6.Rigidity.Pentagon.Smooth
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

abbrev Config (m : ℕ) := {x : Fin m → ℝ // StrictMono x}

def affine (x y : Config m) (s : ℝ) (i : Fin m) : ℝ := (1-s)*x.val i + s*y.val i

theorem affine_continuous (x y : Config m) : Continuous (affine x y) := by
  refine continuous_pi fun i => ?_
  unfold affine
  fun_prop

def interpolate (x y : Config m) (s : ℝ) (hs : 0 ≤ s) (ht : s < 1) : Config m :=
  ⟨affine x y s,fun _ _ h => add_lt_add_of_lt_of_le
     (mul_lt_mul_of_pos_left (x.property h) (sub_pos.mpr ht))
     (mul_le_mul_of_nonneg_left (y.property h).le hs)⟩

def linear (f : ℤ → Config m) (s : ℝ) : Config m :=
  interpolate (f ⌊s⌋) (f (⌊s⌋+1)) (Int.fract s) (Int.fract_nonneg s) (Int.fract_lt_one s)

theorem linear_at (f : ℤ → Config m) (n : ℤ) : linear f n = f n := by
  apply Subtype.ext
  funext i
  simp [linear,interpolate,affine]

theorem piece (f : ℤ → Config m) {n : ℤ} {s : ℝ} (hn : ⌊s⌋ = n) :
    (linear f s).val = affine (f n) (f (n+1)) (s - n) := by
  subst n
  rfl

theorem linear_continuous (f : ℤ → Config m) : Continuous (linear f) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun s => (linear f s).val)
  let line (n : ℤ) (s : ℝ) := affine (f n) (f (n+1)) (s - n)
  have cont (n : ℤ) : Continuous (line n) :=
    (affine_continuous _ _).comp (continuous_id.sub continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro s
  rcases (Int.floor_le s).eq_or_lt with e|e
  · obtain ⟨n,rfl⟩ : ∃ n : ℤ, (n : ℝ) = s := ⟨_,e⟩
    apply continuousAt_iff_continuous_left_right.mpr
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic]
      have lt : line (n-1) n = (linear f n).val := by
        funext i
        simp [line,affine,linear_at]
      apply Tendsto.congr' (f₁:=line (n-1))
      · filter_upwards [tendsto_pure.mp (tendsto_floor_left_pure_sub_one (α:=ℝ) n)] with u hu
        exact (piece f hu).symm
      change Tendsto _ _ (𝓝 (linear f n).val)
      rw [← lt]
      exact (cont _).continuousWithinAt
    · have rt : line n n = (linear f n).val := (piece f (Int.floor_intCast n)).symm
      apply Tendsto.congr' (f₁:=line n)
      · filter_upwards [tendsto_pure.mp (tendsto_floor_right_pure (α:=ℝ) n)] with u hu
        exact (piece f hu).symm
      change Tendsto _ _ (𝓝 (linear f n).val)
      rw [← rt]
      exact (cont _).continuousWithinAt
  apply Tendsto.congr' (f₁:=line ⌊s⌋)
  · filter_upwards [Ioo_mem_nhds e (Int.lt_floor_add_one s)] with u hu
    exact (piece f (Int.floor_eq_iff.mpr ⟨hu.1.le,hu.2⟩)).symm
  exact (cont _).continuousAt

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
