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
public import LeanK6.Moduli.RootStacks.Metrics.Transition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Harmonic Linearization Algebraic Algebraic.Presentation

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : Elliptic.ClosedHermitianForm Γ X)
    (A : Presentation)

local instance : CompleteSpace K.E := FiniteDimensional.completeSpace ℂ K.E

structure Lift (x : A.V) where
  center : X
  φ : A.V → K.E
  zero : φ x = 0
  hol : ContDiffAt ℂ ∞ φ x
  immersion : Function.Injective (fderiv ℂ φ x)

variable {K A}

namespace Lift

variable {x y : A.V} (a : Lift K A x)

def label (u : A.V) := K.c a.center (a.φ u)

def gramAt : A.V →L[ℂ] A.V := gram (fderiv ℂ a.φ x)

def extended := pull a.φ (metric K a.center a.φ)

theorem extended_center : a.extended x = a.gramAt := by
  apply ContinuousLinearMap.ext
  intro v
  exact ext_inner_right ℂ fun w => by
    rw [extended,pull_inner,metric_center _ a.zero,gramAt,gram_inner]
    rfl

theorem extended_smooth : ContDiffAt ℝ ∞ a.extended x :=
  pull_smooth a.hol (metric_smooth _ a.hol a.zero)

theorem extended_closed (v w u : A.V) : dOmega a.extended x v w u = 0 :=
  pull_closed a.hol (metric_flat K a.hol a.zero) (metric_center K a.zero) v w u

theorem hermitian (v w : A.V) :
    Inner.inner ℂ (a.gramAt v) w = Inner.inner ℂ v (a.gramAt w) := by
  rw [gramAt,gram_inner,inner_gram]

theorem positive (v : A.V) (h : v ≠ 0) :
    0 < (Inner.inner ℂ (a.gramAt v) v).re := by
  have ne : fderiv ℂ a.φ x v ≠ 0 := fun e => h (a.immersion (e.trans (map_zero _).symm))
  rw [gramAt,gram_inner,inner_self_eq_norm_sq_to_K]
  change 0 < ((‖fderiv ℂ a.φ x v‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr ne)

theorem compare (inj : ChartsInjective K) (b : Lift K A y)
    (f : A.V → A.V) (e : f y = x) (d : DifferentiableAt ℂ f y)
    (t : Γ) (h : ∀ᶠ z in 𝓝 y, b.label z = t • a.label (f z))
    (v w : A.V) :
    Inner.inner ℂ (b.gramAt v) w =
      Inner.inner ℂ (a.gramAt (fderiv ℂ f y v)) (fderiv ℂ f y w) := by
  subst x
  have da := a.hol.differentiableAt (by simp)
  have ha : (a.φ ∘ f) y ∈ ball 0 (K.r a.center) := by
    rw [Function.comp_apply,a.zero]
    exact mem_ball_self (K.pos _)
  have ha' := compare_normal K inj (da.comp y d) (b.hol.differentiableAt (by simp))
    ha b.zero t h v w
  rw [metric_center K (show (a.φ ∘ f) y = 0 from a.zero),fderiv_comp y da d] at ha'
  rw [gramAt,gramAt,gram_inner,gram_inner]
  exact ha'.symm

theorem near (inj : ChartsInjective K) :
    ∀ᶠ z in 𝓝 x, ∀ b : Lift K A z, (∃ t : Γ, ∀ᶠ w in 𝓝 z, b.label w = t • a.label w) →
      a.extended z = b.gramAt := by
  have h : ∀ᶠ z in 𝓝 x, a.φ z ∈ ball 0 (K.r a.center) := by
    exact a.hol.continuousAt (isOpen_ball.mem_nhds (by rw [a.zero]; exact mem_ball_self (K.pos _)))
  filter_upwards [h,(a.hol.of_le (m:=1) (by simp)).eventually
    (by simp)] with z hz dz
  rintro b ⟨t,ht⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [extended,pull_inner,gramAt,gram_inner]
  exact compare_normal K inj (dz.differentiableAt (by simp)) (b.hol.differentiableAt (by simp))
    hz b.zero t ht v w

end Lift

end LeanK6.Divisibility.RootMetric
end
