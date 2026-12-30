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

public import LeanK6.Moduli.Stacks.MetricChoice.Transition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Uniformization.Normal
open CategoryTheory Topology Set Filter Metric
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

variable {A : Orbifold.Atlas} {D K L : Normal A} {x : A.Orb}

namespace Rechart
variable (f : Rechart D K x)

def tangent : D.E →L[ℂ] K.E := fderiv ℂ f.φ 0

theorem tends : Tendsto f.φ (𝓝 0) (𝓝 0) := by
  simpa only [f.centre] using f.hol.continuousAt.tendsto

theorem germ_eq (g : Rechart D K x) : f.φ =ᶠ[𝓝 0] g.φ := by
  have n : K.domain x ∈ 𝓝 0 := ball_mem_nhds _ (K.pos _)
  filter_upwards [f.coords,g.coords,f.tends.eventually n,g.tends.eventually n]
    with z he hu hz hv
  exact congrArg Subtype.val ((K.embedding (A.point x)).injective
    (a₁ := ⟨_,hz⟩) (a₂ := ⟨_,hv⟩) (he.symm.trans hu))

theorem tangent_eq (g : Rechart D K x) : f.tangent = g.tangent :=
  (f.germ_eq g).fderiv_eq

def refl (D : Normal A) (x : A.Orb) : Rechart D D x :=
  ⟨id,rfl,contDiffAt_id,Eventually.of_forall (fun _ => rfl)⟩

def trans (g : Rechart K L x) : Rechart D L x where
  φ := g.φ ∘ f.φ
  centre := by rw [Function.comp_apply,f.centre,g.centre]
  hol := ContDiffAt.comp 0 (by rw [f.centre]; exact g.hol) f.hol
  coords := by
    filter_upwards [f.coords,f.tends.eventually g.coords] with z a b
    exact a.trans b

theorem tangent_id (u : Rechart D D x) : u.tangent = 1 := by
  rw [u.tangent_eq (refl D x)]
  exact fderiv_id

theorem tangent_trans (g : Rechart K L x) (u : Rechart D L x) :
    u.tangent = g.tangent.comp f.tangent := by
  rw [u.tangent_eq (f.trans g)]
  have t := fderiv_comp (𝕜 := ℂ) (f := f.φ) (g := g.φ) 0 (by
    rw [f.centre]
    exact g.hol.differentiableAt (by simp)) (f.hol.differentiableAt (by simp))
  rw [f.centre] at t
  exact t

theorem inverse_tangent (g : Rechart K D x) : g.tangent.comp f.tangent = 1 :=
  (f.tangent_trans g (refl D x)).symm.trans (tangent_id _)

def tangentEquiv (g : Rechart K D x) : D.E ≃L[ℂ] K.E where
  toLinearEquiv :=
    { f.tangent.toLinearMap with
      invFun := g.tangent
      left_inv := fun _ => DFunLike.congr_fun (f.inverse_tangent g) _
      right_inv := fun _ => DFunLike.congr_fun (g.inverse_tangent f) _ }
  continuous_toFun := f.tangent.continuous
  continuous_invFun := g.tangent.continuous

end Rechart

end LeanK6.Divisibility.Uniformization.Normal
end

