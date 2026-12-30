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

public import LeanK6.Moduli.Stacks.NormalAction.Manifold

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


namespace Manifold
variable (X : Manifold)

def Acts (p : X.M.space) (g : X.M.group) (T : X.E ≃ₗᵢ[ℂ] X.E) : Prop :=
  ∀ᶠ z in 𝓝 (0 : X.E), g • X.K.c p z = X.K.c p (T z)

variable {X} {p : X.M.space} {g h : X.M.group} {T U : X.E ≃ₗᵢ[ℂ] X.E}

theorem Acts.fixes (a : X.Acts p g T) : g • p = p := by
  have e := a.self_of_nhds
  rwa [map_zero,X.K.centre] at e

theorem Acts.mul (a : X.Acts p g T) (b : X.Acts p h U) :
    X.Acts p (g*h) (T*U) := by
  have k : Tendsto U (𝓝 0) (𝓝 0) := by simpa using U.continuous.tendsto 0
  filter_upwards [k.eventually a,b] with z r t
  rw [mul_smul,t,r]
  rfl

theorem Acts.inv (a : X.Acts p g T) : X.Acts p g⁻¹ T⁻¹ := by
  have k : Tendsto T.symm (𝓝 0) (𝓝 0) := by simpa using T.symm.continuous.tendsto 0
  filter_upwards [k.eventually a] with z r
  rw [T.apply_symm_apply] at r
  exact inv_smul_eq_iff.mpr r.symm

theorem Acts.unique (a : X.Acts p g T) (b : X.Acts p g U) : T = U := by
  have := X.plain p
  have k : (T : X.E → X.E) =ᶠ[𝓝 0] U := by
    filter_upwards [a,b,ball_mem_nhds (0:X.E) (X.K.pos p)] with z r s hz
    exact X.K.inj p (by simpa [mem_ball_zero_iff] using hz)
      (by simpa [mem_ball_zero_iff] using hz) (r.symm.trans s)
  have e := k.fderiv_eq (𝕜:=ℂ)
  change fderiv ℂ (T.toLinearIsometry.toContinuousLinearMap) 0 =
    fderiv ℂ (U.toLinearIsometry.toContinuousLinearMap) 0 at e
  rw [ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv] at e
  ext x
  exact DFunLike.congr_fun e x

variable (X)

def turns (p : X.M.space) : Subgroup (X.E ≃ₗᵢ[ℂ] X.E) where
  carrier := {T | ∃ g, X.Acts p g T}
  one_mem' := ⟨1,Eventually.of_forall (fun _ => one_smul _ _)⟩
  mul_mem' := fun ⟨g,a⟩ ⟨h,b⟩ => ⟨g*h,a.mul b⟩
  inv_mem' := fun ⟨g,a⟩ => ⟨g⁻¹,a.inv⟩

instance finite_turns (p : X.M.space) : Finite (X.turns p) := by
  have e (a : X.turns p) : ∃ g, X.Acts p g a.val := a.property
  let f : X.turns p → {g : X.M.group | g • p = p} :=
    fun a => ⟨(e a).choose,(e a).choose_spec.fixes⟩
  have := (X.finite p).to_subtype
  refine Finite.of_injective f fun a b h => Subtype.ext ?_
  have w : (e a).choose = (e b).choose := congrArg Subtype.val h
  exact (e a).choose_spec.unique (w.symm ▸ (e b).choose_spec)

end Manifold

end LeanK6.Divisibility.NormalAction
end

