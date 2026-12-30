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
public import LeanK6.SphereIntegrality.NormDeformations.Coords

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

section Linear
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {a L : E →L[ℂ] E}

theorem norm_square (L : E →L[ℂ] E) :
    ‖L.comp (adjoint L)‖ = ‖L‖*‖L‖ := by
  simpa only [adjoint_adjoint,LinearIsometryEquiv.norm_map] using norm_adjoint_comp_self (adjoint L)

theorem norm_step (h : 1 = L.comp (a.comp (adjoint L))) (b : ‖1-a‖ ≤ 1/2) : ‖L‖ ≤ 2 := by
  have t : ‖L.comp ((1-a).comp (adjoint L))‖ ≤ ‖L‖ * (1/2 * ‖L‖) := by
    apply (L.opNorm_comp_le _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply ((1-a).opNorm_comp_le _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  have z : L.comp (adjoint L) = L.comp ((1-a).comp (adjoint L)) + 1 := by
    nth_rw 2 [h]
    ext x
    simp
  have e := norm_add_le (L.comp ((1-a).comp (adjoint L))) (1 : E →L[ℂ] E)
  rw [← z,norm_square] at e
  have y : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le
  nlinarith

theorem iso_bound (h : 1 = L.comp ((1 : E →L[ℂ] E).comp (adjoint L))) : ‖L‖ ≤ 1 := by
  have a : ‖L.comp ((1 : E →L[ℂ] E).comp (adjoint L))‖ ≤ 1 := by rw [← h]; exact norm_id_le
  change ‖L.comp (adjoint L)‖ ≤ 1 at a
  rw [norm_square] at a
  nlinarith

end Linear

theorem origin (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (p : X) (g : Γ) :
    let f := change D (g • p) g p
    f 0 = 0 ∧ HasStrictFDerivAt f (diff D (g • p) g p 0) 0 ∧
    Function.Surjective (diff D (g • p) g p 0) ∧ ‖diff D (g • p) g p 0‖ ≤ 1 ∧
    ∀ᶠ z in 𝓝 0, g • D.c p z = D.c (g • p) (f z) := by
  have e : g • D.c p 0 = D.c (g • p) 0 := by rw [D.centre,D.centre]
  have i : (0:D.E) ∈ ball 0 (D.r (g • p)) := mem_ball_self (D.pos _)
  have j : (0:D.E) ∈ ball 0 (D.r p) := mem_ball_self (D.pos _)
  obtain ⟨a,b,c,d⟩ := laws i j e
  refine ⟨change_at i e,c,b,?_,(change_smooth i j e).mono fun _ k => k.2.2⟩
  rw [D.one,D.one] at a
  rw [d,norm_restrictScalars]
  exact iso_bound a

theorem small (D : ClosedHermitianForm Γ X) [∀ u, Subsingleton (D.chart u).G] (p : X) :
    ∃ r, 0 < r ∧ r ≤ D.r p ∧ ∀ z ∈ ball 0 r, ‖atPoint D p z‖ ≤ 2 := by
  have a : (0:D.E) ∈ ball 0 (D.r p) := mem_ball_self (D.pos _)
  have c : ContinuousAt (fun z => ‖1-D.a p z‖) 0 :=
    (continuousAt_const.sub ((D.smooth p).continuousOn.continuousAt (isOpen_ball.mem_nhds a))).norm
  have b := c.eventually (gt_mem_nhds (by rw [D.one,sub_self,norm_zero]; norm_num :
    ‖1-D.a p 0‖ < 1/2))
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp b
  refine ⟨_,lt_min hr (D.pos p),min_le_right _ _,fun z hz => ?_⟩
  have h := ball_subset_ball (min_le_right _ _) hz
  obtain ⟨l,_,_,d⟩ := laws (g := 1) (mem_ball_self (D.pos (D.c p z))) h
    (by rw [D.centre,one_smul])
  rw [D.one] at l
  rw [atPoint,d,norm_restrictScalars]
  exact norm_step l (le_of_lt (k (ball_subset_ball (min_le_left _ _) hz)))

end Chart

end Tilt
end SphereIntegrality
end
