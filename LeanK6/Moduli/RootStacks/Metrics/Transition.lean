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
public import LeanK6.Moduli.RootStacks.Metrics.Normal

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

open LeanK6.PeriodMaps.Harmonic Linearization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Γ X : Type} [Group Γ] [MulAction Γ X] (K : Elliptic.ClosedHermitianForm Γ X)
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
local instance : CompleteSpace K.E := FiniteDimensional.completeSpace ℂ K.E

def ChartsInjective : Prop := ∀ p, Set.InjOn (K.c p) (ball 0 (K.r p))

variable {x : E} {p q : X} {a b : E → K.E}

omit [FiniteDimensional ℂ E] in
theorem compare_normal (inj : ChartsInjective K)
    (da : DifferentiableAt ℂ a x) (db : DifferentiableAt ℂ b x)
    (ha : a x ∈ ball 0 (K.r p)) (e : b x = 0)
    (t : Γ) (comp : ∀ᶠ z in 𝓝 x, K.c q (b z) = t • K.c p (a z)) (v w : E) :
    Inner.inner ℂ (metric K p a x (fderiv ℂ a x v)) (fderiv ℂ a x w) =
      Inner.inner ℂ (fderiv ℂ b x v) (fderiv ℂ b x w) := by
  have hb : b x ∈ ball 0 (K.r q) := by rw [e]; exact mem_ball_self (K.pos q)
  obtain ⟨φ,N,o,y,_,hφx,dφ,maps,hc,hg⟩ := K.change p q t _ ha _ hb comp.self_of_nhds
  have eq : a =ᶠ[𝓝 x] φ ∘ b := by
    filter_upwards [comp,da.continuousAt (isOpen_ball.mem_nhds ha),
      db.continuousAt (o.mem_nhds y)] with z hz ap bq
    exact inj p ap (maps bq) (MulAction.injective t (hz.symm.trans (hc _ bq)))
  have df := (dφ.contDiffAt (o.mem_nhds y)).differentiableAt (by simp)
  have h := hg _ y
  rw [hφx,e,K.one] at h
  have d : fderiv ℂ a x = (fderiv ℂ φ 0).comp (fderiv ℂ b x) := by
    rw [eq.fderiv_eq, fderiv_comp x df db,e]
  rw [d]
  exact cancel_gram _ _ (invertible_of_posdef (K.posdef p _ ha)) h _ _

end LeanK6.Divisibility.RootMetric
end
