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

public import LeanK6.Moduli.Stacks.NormalAction.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


open Line
open Spheres (scale)
variable {X Γ : Type} [TopologicalSpace X] [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
  {S : Immersed X} (move : S.Moves Γ)

include move in
theorem rotates (p : X) (g : Γ) (k : g • p = p) :
    ∃ T : S.E ≃ₗᵢ[ℂ] S.E, ∀ᶠ z in 𝓝 (0:S.E), g • S.c S.normal p z = S.c S.normal p (T z) := by
  have h : S.c S.normal p 0 = g⁻¹ • S.c S.normal p 0 := by
    rw [S.centre]
    exact (inv_smul_eq_iff.mpr k.symm).symm
  have m : (0:S.E) ∈ ball (0:S.E) (S.normal p).r := S.mem_zero
  obtain ⟨φ,N,o,u,_,r,d,_,b,_⟩ := S.change move p p g⁻¹ 0 m 0 m h
  obtain ⟨T,t,e⟩ := ambient move p g
  rw [k] at e
  have eq : ∀ᶠ z in 𝓝 (0:S.E), g • S.c S.normal p z = S.c S.normal p (φ z) :=
    Eventually.mono (o.mem_nhds u) fun z hz => (inv_smul_eq_iff.mp (b z hz).symm).symm
  have j : HasFDerivAt (S.J S.normal p) (S.normal p).ι.toContinuousLinearMap 0 := by
    have d₀ := ((S.J_smooth (N:=S.normal) (p:=p) m).differentiableAt (by simp)).hasFDerivAt
    have a : fderiv ℂ (S.J S.normal p) 0 = (S.normal p).ι.toContinuousLinearMap := (S.normal p).deriv
    rwa [a] at d₀
  obtain ⟨L,hL⟩ := orthogonal (S.normal p).ι j
    (Eventually.mono (ball_mem_nhds _ (S.normal p).pos) (S.normal p).eq) T t r
    ((d.contDiffAt (o.mem_nhds u)).differentiableAt (by simp))
    (eq.mono fun z hz => by rw [Immersed.J,← hz,e];rfl)
  refine ⟨L,?_⟩
  filter_upwards [eq,hL] with z hz a
  rw [hz,a]

def LinearAction (K : ClosedHermitianForm Γ X) : Prop :=
  ∀ p : X, ∀ g : Γ, g • p = p →
    ∃ T : K.E ≃ₗᵢ[ℂ] K.E, ∀ᶠ z in 𝓝 (0:K.E), g • K.c p z = K.c p (T z)

end LeanK6.Divisibility.NormalAction
end

