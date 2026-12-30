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
public import LeanK6.SphereIntegrality.ComplexAnalysis.LogPart

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
open Complex
open scoped Real
variable {c z w : ℂ} {R : ℝ} {f b : ℂ → ℂ}

def sumZeros (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (b : ℂ → ℂ) :=
  ∑ w ∈ zeros f c R, (analyticOrderNatAt f w:ℂ) * b w

def CInt (c : ℂ) (R : ℝ) (b : ℂ → ℂ) := (2 * π * I : ℂ)⁻¹ * ∮ w in C(c,R), b w

theorem CInt_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : E} {L : E × ℂ → ℂ} (a : 0 ≤ R) (h : ∀ z ∈ sphere c R, Hol L (x,z)) :
    Hol (fun y => CInt c R (fun z => L (y,z))) x :=
  (Hol.const _).mul (circle_hol a h)

theorem CInt_zero (a : 0 < R) (h : ∀ z ∈ closedBall c R, Hol b z) : CInt c R b = 0 := by
  have k : DifferentiableOn ℂ b (closedBall c R) := fun z e => (h z e).diff.differentiableWithinAt
  rw [CInt,(k.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero a.le,mul_zero]

theorem CInt_value (h : ∀ z ∈ closedBall c R, Hol b z) (r : w ∈ ball c R) :
    CInt c R (fun y => (y-w)⁻¹ * b y) = b w := by
  have k : DifferentiableOn ℂ b (closedBall c R) := fun z e => (h z e).diff.differentiableWithinAt
  exact (k.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul r

theorem CInt_sub (h : CircleIntegrable f c R) (k : CircleIntegrable b c R) :
    CInt c R (fun z => f z - b z) = CInt c R f - CInt c R b := by
  simp only [CInt,circleIntegral.integral_sub h k,mul_sub]

theorem CInt_congr (e : 0 ≤ R) (h : Set.EqOn f b (sphere c R)) : CInt c R f = CInt c R b := by
  rw [CInt,CInt,circleIntegral.integral_congr e h]

theorem CInt_mul (c : ℂ) (R : ℝ) (l : ℂ) (b : ℂ → ℂ) :
    CInt c R (fun y => l * b y) = l * CInt c R b := by
  rw [CInt,CInt,circleIntegral.integral_const_mul,mul_left_comm]

theorem CInt_sum {ι : Type} {s : Finset ι} {L : ι → ℂ → ℂ} (h : ∀ i ∈ s, CircleIntegrable (L i) c R) :
    CInt c R (fun z => ∑ i ∈ s, L i z) = ∑ i ∈ s, CInt c R (L i) := by
  simp only [CInt,circleIntegral.integral_fun_sum h,Finset.mul_sum]

theorem pole_value (a : w ∈ ball c R) (h : ∀ z ∈ closedBall c R, Hol b z) :
    CInt c R (fun y => pole f w y * b y) = (analyticOrderNatAt f w:ℂ) * b w := by
  rw [← CInt_value h a,← CInt_mul]
  simp only [pole,div_eq_mul_inv,mul_assoc]

namespace Disc
variable (h : Disc f c R)
include h

theorem formula (k : ∀ z ∈ closedBall c R, Hol b z) :
    CInt c R (fun z => (deriv f z / f z) * b z) = sumZeros f c R b := by
  let L := fun w y => pole f w y * b y
  have e : ∀ w ∈ zeros f c R, CircleIntegrable (L w) c R := by
    intro w m
    apply ContinuousOn.circleIntegrable h.pos.le
    intro z hz
    exact ((pole_hol (f := f) (sphere_disjoint_ball.ne_of_mem hz (h.interior m))).mul
      (k _ (sphere_subset_closedBall hz))).cont.continuousWithinAt
  have r : CircleIntegrable (fun z => (deriv f z / f z) * b z) c R :=
    ContinuousOn.circleIntegrable h.pos.le (fun y a =>
      ((h.residue_cont a).mul (k _ (sphere_subset_closedBall a)).cont).continuousWithinAt)
  have a : CInt c R (fun y => ∑ w ∈ zeros f c R, L w y) = sumZeros f c R b := by
    rw [CInt_sum e]
    exact Finset.sum_congr rfl fun _ hw => pole_value (h.interior hw) k
  have bc : CircleIntegrable (fun y => ∑ w ∈ zeros f c R, L w y) c R := by
    simpa only [← Finset.sum_apply] using CircleIntegrable.sum _ e
  rw [← a,← sub_eq_zero,← CInt_sub r bc]
  apply Eq.trans _ (CInt_zero (b := fun y => fill (remainder f c R) y * b y) h.pos
    (fun z m => (h.remainder_hol m).mul (k z m)))
  apply CInt_congr h.pos.le
  intro z g
  dsimp only [L]
  rw [fill_eq (h.remainder_off (sphere_subset_closedBall g) (h.boundary z g)).cont,
    remainder,sub_mul,polarSum,Finset.sum_mul]
end Disc
end ComplexAnalysis

end Tilt
end SphereIntegrality
end
