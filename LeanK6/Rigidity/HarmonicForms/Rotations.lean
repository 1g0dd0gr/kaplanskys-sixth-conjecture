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

public import LeanK6.Rigidity.HarmonicForms.Interior

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


structure Rotations (𝕜 : Type) [NontriviallyNormedField 𝕜] {W X : Type}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (c : W → X) (r : ℝ) where
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  turn : G → (W ≃ₗᵢ[𝕜] W)
  unit : ∀ x, turn 1 x = x
  mul : ∀ g h x, turn (g*h) x = turn g (turn h x)
  faithful : Function.Injective turn
  fixed : ∀ g, ∀ x ∈ ball (0 : W) r, c (turn g x) = c x
  orbit : ∀ x ∈ ball (0 : W) r, ∀ y ∈ ball (0 : W) r, c x = c y → ∃ g, y = turn g x

attribute [instance] Rotations.grp Rotations.fin

namespace Rotations
variable {X W V 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {c : W → X} {r : ℝ}

def trivial (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 W]
    (h : InjOn c (ball (0 : W) r)) : Rotations 𝕜 c r where
  G := Unit
  turn _ := LinearIsometryEquiv.refl _ _
  unit _ := rfl
  mul _ _ _ := rfl
  faithful := fun _ _ _ => Subsingleton.elim _ _
  fixed _ _ _ := rfl
  orbit _ hx _ hy e := ⟨(),(h hx hy e).symm⟩

variable (R : Rotations 𝕜 c r)

theorem inv (g : R.G) (x : W) : R.turn g⁻¹ (R.turn g x) = x := by
  rw [← R.mul,inv_mul_cancel,R.unit]

theorem mem (g : R.G) {x : W} {δ : ℝ} : R.turn g x ∈ ball (0 : W) δ ↔ x ∈ ball (0 : W) δ := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,LinearIsometryEquiv.norm_map]

theorem closed (g : R.G) {x : W} {δ : ℝ} :
    R.turn g x ∈ closedBall (0 : W) δ ↔ x ∈ closedBall (0 : W) δ := by
  rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]

include R in
theorem norm {x y : W} (hx : x ∈ ball (0 : W) r) (hy : y ∈ ball (0 : W) r) (e : c x = c y) :
    ‖x‖ = ‖y‖ := by
  obtain ⟨g,rfl⟩ := R.orbit x hx y hy e
  exact ((R.turn g).norm_map x).symm

section
variable [AddCommMonoid V]

def total (f : W → V) (x : W) : V := ∑ g, f (R.turn g x)

theorem total_move (f : W → V) (g : R.G) (x : W) : R.total f (R.turn g x) = R.total f x := by
  unfold total
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => congrArg f (R.mul h g x).symm

theorem total_eq (f : W → V) {x y : W} (hx : x ∈ ball (0 : W) r) (hy : y ∈ ball (0 : W) r)
    (e : c x = c y) : R.total f x = R.total f y := by
  obtain ⟨g,rfl⟩ := R.orbit x hx y hy e
  exact (R.total_move f g x).symm

end

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

