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
public import LeanK6.SphereIntegrality.WeightProfiles.Groups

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}
namespace Chart
open ContinuousLinearMap

section Algebra
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {a L : E →L[ℂ] E}

theorem inverse_bound (h : 1 = L.comp (a.comp (adjoint L))) (f : Covec E) :
    ‖f‖ ≤ ‖f.comp (L.restrictScalars ℝ)‖ * (‖a‖ * ‖L‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have e : f u = f.comp (L.restrictScalars ℝ) (a (adjoint L u)) :=
    congrArg f (congrArg (fun q : E →L[ℂ] E => q u) h)
  rw [e]
  apply ((f.comp (L.restrictScalars ℝ)).le_opNorm _).trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (a.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [LinearIsometryEquiv.norm_map] using (adjoint L).le_opNorm u

theorem isometry (h : 1 = L.comp ((1 : E →L[ℂ] E).comp (adjoint L))) (f : Covec E) :
    ‖f.comp (L.restrictScalars ℝ)‖ = ‖f‖ := by
  refine le_antisymm ?_ ((inverse_bound h f).trans (mul_le_of_le_one_right (norm_nonneg _) ?_))
  · apply (f.opNorm_comp_le _).trans
    rw [norm_restrictScalars]
    exact mul_le_of_le_one_right (norm_nonneg _) (iso_bound h)
  exact (mul_le_of_le_one_right (norm_nonneg _) (iso_bound h)).trans norm_id_le

end Algebra

theorem pull_iso (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (x : X) (g : Γ) (f : Covec D.E) :
    ‖f.comp (diff D (g • x) g x 0)‖ = ‖f‖ := by
  obtain ⟨a,_,_,b⟩ := laws (g := g) (mem_ball_self (D.pos (g • x)))
    (mem_ball_self (D.pos x)) (by rw [D.centre,D.centre])
  rw [D.one,D.one] at a
  rw [b]
  exact isometry a f

theorem shifts (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (p : X) (g : Γ) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ‖back D (g • p) (g • y)‖ ≤ 2 * ‖back D p y‖ := by
  let _ := D.top
  obtain ⟨a,h,_,b,_⟩ := origin D p g
  obtain ⟨U,u,e⟩ := square_nhds (strict_lip h)
  dsimp only
  rw [← center D p,eventually_map]
  filter_upwards [u,ball_mem_nhds _ (D.pos p)] with z hz m
  have d := e z hz _ (mem_of_mem_nhds u)
  rw [a,sub_zero,sub_zero] at d
  rw [back_c m]
  exact d.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem bounds (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (p : X) :
    ∀ᶠ z in 𝓝 (0:D.E), z ∈ ball 0 (D.r p) ∧ ‖atPoint D p z‖ ≤ 2 ∧
      (∀ f : Covec D.E, ‖f‖ ≤ ‖f.comp (atPoint D p z)‖ * 4) ∧
      ‖diff D p 1 (D.c p z) 0‖ ≤ 2 := by
  obtain ⟨r,e,k,b⟩ := small D p
  have c := (D.smooth p).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (D.pos p)))
  have n : ‖D.a p 0‖ < 2 := by rw [D.one]; exact lt_of_le_of_lt norm_id_le (by norm_num)
  filter_upwards [ball_mem_nhds _ e,c.norm.eventually (gt_mem_nhds n)] with z hz az
  have m := ball_subset_ball k hz
  have t := b z hz
  refine ⟨m,t,?_,?_⟩
  · obtain ⟨a,_,_,d⟩ := laws (g := 1) (mem_ball_self (D.pos (D.c p z))) m (by rw [D.centre,one_smul])
    rw [D.one] at a
    rw [atPoint,d,norm_restrictScalars] at t
    intro f
    rw [atPoint,d]
    exact (inverse_bound a f).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul az.le t (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _))
  · obtain ⟨a,_,_,d⟩ := laws (g := 1) m (mem_ball_self (D.pos (D.c p z))) (by rw [D.centre,one_smul])
    rw [D.one] at a
    rw [d,norm_restrictScalars]
    rw [a] at az
    change ‖_ ∘L adjoint _‖ < 2 at az
    rw [norm_square] at az
    nlinarith

end Chart

end Tilt
end SphereIntegrality
end
