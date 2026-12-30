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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCWinding
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Mark

open LeanK6.PeriodMaps.Atlas PathClasses
open scoped unitInterval

section Power

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Integer power taken pointwise, with both endpoints fixed at one. -/
def pointZPow (γ : Path (1 : G) 1) (a : ℤ) : Path (1 : G) 1 where
  toFun t := γ t ^ a
  continuous_toFun := γ.continuous.zpow a
  source' := by rw [γ.source, one_zpow]
  target' := by rw [γ.target, one_zpow]

@[simp] theorem pointZPow_apply (γ : Path (1 : G) 1) (a : ℤ) (t : I) :
    pointZPow γ a t = γ t ^ a := rfl

/-- Pointwise integer powers induce the same powers in the fundamental group. -/
theorem loop_pointZPow (γ : Path (1 : G) 1) (a : ℤ) :
    loop (pointZPow γ a) = loop γ ^ a := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have e : pointZPow γ (n : ℤ) = SNC.pointPower γ n :=
      Path.ext (funext fun t => zpow_natCast (γ t) n)
    rw [e, SNC.loop_pointPower, zpow_natCast]
  · rw [zpow_neg, zpow_natCast, ← SNC.loop_pointPower]
    apply eq_inv_of_mul_eq_one_left
    have e : SNC.pointMul (pointZPow γ (-(n : ℤ))) (SNC.pointPower γ n) = Path.refl 1 := by
      apply Path.ext
      funext t
      change γ t ^ (-(n : ℤ)) * γ t ^ n = 1
      rw [zpow_neg, zpow_natCast, inv_mul_cancel]
    rw [← SNC.loop_pointMul, e, PathClasses.refl]

end Power

variable {z : ℂˣ}

/-- Translate the base point of a loop in the units to one by division. -/
def normalize (γ : Path z z) : Path (1 : ℂˣ) 1 where
  toFun t := γ t / z
  continuous_toFun := γ.continuous.div' continuous_const
  source' := by rw [γ.source, div_self']
  target' := by rw [γ.target, div_self']

@[simp] theorem normalize_apply (γ : Path z z) (t : I) :
    normalize γ t = γ t / z := rfl

/-- One positive turn, t ↦ z exp(2πit). -/
def positive (z : ℂˣ) : Path z z where
  toFun t := z * Circle.toUnits (Circle.exp (2 * Real.pi * (t : ℝ)))
  continuous_toFun := by
    have h : Continuous Circle.toUnits :=
      Units.continuous_iff.mpr ⟨continuous_subtypeVal,
        continuous_subtypeVal.inv₀ (fun w : Circle => w.coe_ne_zero)⟩
    exact continuous_const.mul (h.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)))
  source' := by rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, Circle.exp_zero, map_one, mul_one]
  target' := by rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, Circle.exp_two_pi, map_one, mul_one]

theorem positive_apply (z : ℂˣ) (t : I) :
    positive z t = z * Circle.toUnits (Circle.exp (2 * Real.pi * (t : ℝ))) := rfl

@[simp] theorem normalize_positive (z : ℂˣ) : normalize (positive z) = positive 1 := by
  apply Path.ext
  funext t
  rw [normalize_apply, positive_apply, positive_apply, one_mul, mul_comm, mul_div_cancel_right]

section Local

variable {D : Set ℂ} (γ : Path z z) (a : ℤ) (U : ℂ → ℂˣ)
    (c : ContinuousOn U D) (hγ : ∀ t : I, (γ t : ℂ) ∈ D)

/-- The frame along γ divided by its value at the base point. -/
def frameOn : Path (1 : ℂˣ) 1 where
  toFun t := (γ t ^ a * U (γ t)) / (z ^ a * U z)
  continuous_toFun := ((γ.continuous.zpow a).mul
    (c.comp_continuous (Units.continuous_val.comp γ.continuous) hγ)).div' continuous_const
  source' := by rw [γ.source, div_self']
  target' := by rw [γ.target, div_self']

@[simp] theorem frameOn_apply (t : I) :
    frameOn γ a U c hγ t = (γ t ^ a * U (γ t)) / (z ^ a * U z) := rfl

/-- Contract only the argument of U, along the segment from γ(t) to z in D.
The integer power stays on the original loop, so negative exponents cause no pole. -/
def frameHomotopyOn (conv : Convex ℝ D) :
    (frameOn γ a U c hγ).Homotopy (pointZPow (normalize γ) a) where
  toFun st := (γ st.2 ^ a *
    U ((γ st.2 : ℂ) + (st.1 : ℝ) • ((z : ℂ) - (γ st.2 : ℂ)))) / (z ^ a * U z)
  continuous_toFun := by
    have hz : (z : ℂ) ∈ D := by simpa only [γ.source] using! hγ 0
    have h : Continuous (fun st : I × I => (γ st.2 : ℂ)) :=
      Units.continuous_val.comp (γ.continuous.comp continuous_snd)
    have k := h.add ((continuous_subtypeVal.comp continuous_fst).smul
      ((continuous_const (y := (z : ℂ))).sub h))
    exact (((γ.continuous.comp continuous_snd).zpow a).mul
      (c.comp_continuous k (fun st => conv.add_smul_sub_mem (hγ st.2) hz st.1.property))).div'
        continuous_const
  map_zero_left t := by
    change (γ t ^ a * U ((γ t : ℂ) + (0 : ℝ) • ((z : ℂ) - (γ t : ℂ)))) /
      (z ^ a * U z) = frameOn γ a U c hγ t
    rw [zero_smul, add_zero, frameOn_apply]
  map_one_left t := by
    change (γ t ^ a * U ((γ t : ℂ) + (1 : ℝ) • ((z : ℂ) - (γ t : ℂ)))) /
      (z ^ a * U z) = (γ t / z) ^ a
    rw [one_smul, add_sub_cancel, mul_div_mul_right_eq_div, div_zpow]
  prop' s t ht := by
    have h : γ t = z := by
      rcases ht with rfl | rfl
      · exact γ.source
      · exact γ.target
    change (γ t ^ a * U ((γ t : ℂ) + (s : ℝ) • ((z : ℂ) - (γ t : ℂ)))) /
      (z ^ a * U z) = frameOn γ a U c hγ t
    rw [frameOn_apply, h, sub_self, smul_zero, add_zero]

theorem frame_winding_on (conv : Convex ℝ D) :
    loop (frameOn γ a U c hγ) = loop (normalize γ) ^ a :=
  (PathClasses.hom (frameHomotopyOn γ a U c hγ conv)).trans (loop_pointZPow _ _)

end Local

/-- The normalized frame for a unit defined on the whole plane. -/
def frame (γ : Path z z) (a : ℤ) (U : C(ℂ, ℂˣ)) : Path (1 : ℂˣ) 1 :=
  frameOn γ a U U.continuous.continuousOn (D := Set.univ) (fun _ => Set.mem_univ _)

@[simp] theorem frame_apply (γ : Path z z) (a : ℤ) (U : C(ℂ, ℂˣ)) (t : I) :
    frame γ a U t = (γ t ^ a * U (γ t)) / (z ^ a * U z) := rfl

def frameHomotopy (γ : Path z z) (a : ℤ) (U : C(ℂ, ℂˣ)) :
    (frame γ a U).Homotopy (pointZPow (normalize γ) a) :=
  frameHomotopyOn γ a U U.continuous.continuousOn (fun _ => Set.mem_univ _) convex_univ

theorem frame_winding (γ : Path z z) (a : ℤ) (U : C(ℂ, ℂˣ)) :
    loop (frame γ a U) = loop (normalize γ) ^ a :=
  (PathClasses.hom (frameHomotopy γ a U)).trans (loop_pointZPow _ _)

theorem positive_winding (z : ℂˣ) (a : ℤ) (U : C(ℂ, ℂˣ)) :
    loop (frame (positive z) a U) = loop (positive 1) ^ a := by
  rw [frame_winding, normalize_positive]

section Frames

variable {J : Type*}

/-- The product class of a family of frames on a common convex domain. -/
theorem frames_winding_on {D : Set ℂ} (γ : Path z z) (a : J → ℤ) (U : J → ℂ → ℂˣ)
    (c : ∀ j, ContinuousOn (U j) D) (hγ : ∀ t : I, (γ t : ℂ) ∈ D) (conv : Convex ℝ D) :
    loop (Path.pi (χ := fun _ : J => ℂˣ) (as := 1) (bs := 1)
      (fun j => frameOn γ (a j) (U j) (c j) hγ)) =
    PathClasses.pi (Y := fun _ : J => ℂˣ) 1 (fun j => loop (normalize γ) ^ (a j)) := by
  rw [← PathClasses.pi_loop]
  exact congrArg (PathClasses.pi (Y := fun _ : J => ℂˣ) 1)
    (funext fun j => frame_winding_on γ (a j) (U j) (c j) hγ conv)

/-- The vector of normalized frames, based at the constant vector one. -/
def frames (γ : Path z z) (a : J → ℤ) (U : J → C(ℂ, ℂˣ)) : Path (1 : J → ℂˣ) 1 :=
  Path.pi (χ := fun _ : J => ℂˣ) (as := 1) (bs := 1) (fun j => frame γ (a j) (U j))

@[simp] theorem frames_apply (γ : Path z z) (a : J → ℤ) (U : J → C(ℂ, ℂˣ)) (t : I) (j : J) :
    frames γ a U t j = (γ t ^ (a j) * U j (γ t)) / (z ^ (a j) * U j z) := rfl

theorem frames_winding (γ : Path z z) (a : J → ℤ) (U : J → C(ℂ, ℂˣ)) :
    loop (frames γ a U) =
      PathClasses.pi (Y := fun _ : J => ℂˣ) 1 (fun j => loop (normalize γ) ^ (a j)) :=
  frames_winding_on γ a (fun j => U j) (fun j => (U j).continuous.continuousOn)
    (fun _ => Set.mem_univ _) convex_univ

theorem frames_component (γ : Path z z) (a : J → ℤ) (U : J → C(ℂ, ℂˣ)) (j : J) :
    (PathClasses.pi (Y := fun _ : J => ℂˣ) 1).symm (loop (frames γ a U)) j =
      loop (normalize γ) ^ (a j) := by
  rw [frames_winding, MulEquiv.symm_apply_apply]

end Frames

end LeanK6.PeriodMaps.Sphere.Geo.Mark
end
