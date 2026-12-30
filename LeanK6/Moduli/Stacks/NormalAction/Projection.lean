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

public import LeanK6.Moduli.Stacks.NormalAction.Ambient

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


variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem orthogonal {C : E → V} {φ : E → E} (j : E →ₗᵢ[ℂ] V)
    (d : HasFDerivAt C j.toContinuousLinearMap 0)
    (r : ∀ᶠ z in 𝓝 (0:E), ContinuousLinearMap.adjoint j.toContinuousLinearMap (C z) = z)
    (T : V →L[ℂ] V) (t : ∀ v w, Inner.inner ℂ (T v) (T w) = Inner.inner ℂ v w)
    (m : φ 0 = 0) (h : DifferentiableAt ℂ φ 0)
    (e : ∀ᶠ z in 𝓝 (0:E), C (φ z) = T (C z)) :
    ∃ A : E ≃ₗᵢ[ℂ] E, ∀ᶠ z in 𝓝 (0:E), φ z = A z := by
  have d' : HasFDerivAt C j.toContinuousLinearMap (φ 0) := by rwa [m]
  have k := (d'.comp 0 h.hasFDerivAt).unique
    ((T.hasFDerivAt.comp 0 d).congr_of_eventuallyEq e)
  let L := fderiv ℂ φ 0
  have eq (x : E) : j (L x) = T (j x) := DFunLike.congr_fun k x
  have i (x y : E) : Inner.inner ℂ (L x) (L y) = Inner.inner ℂ x y := by
    rw [← j.inner_map_map,eq,eq,t,j.inner_map_map]
  let I : E →ₗᵢ[ℂ] E :=
    ⟨L.toLinearMap,fun x => by
      change ‖L x‖ = ‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),norm_eq_sqrt_re_inner (𝕜:=ℂ) x,i]⟩
  let A := LinearIsometryEquiv.ofSurjective I
    (LinearMap.surjective_of_injective (f:=I.toLinearMap) I.injective)
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [m] using h.continuousAt.tendsto
  refine ⟨A,?_⟩
  filter_upwards [r,e,hφ.eventually r] with z h₀ h₁ h₂
  apply ext_inner_left ℂ
  intro u
  obtain ⟨v,rfl⟩ := A.surjective u
  change Inner.inner ℂ (L v) (φ z) = Inner.inner ℂ (L v) (L z)
  conv_lhs => rhs;rw [← h₂]
  rw [ContinuousLinearMap.adjoint_inner_right,h₁]
  change Inner.inner ℂ (j (L v)) (T (C z)) = _
  erw [eq,t,← ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap,h₀,i]

end LeanK6.Divisibility.NormalAction
end

