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
public import LeanK6.Moduli.RootStacks.Metrics.Chart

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

structure Atlas where
  c : A.Charts
  inj : ChartsInjective K
  L : ∀ p x, x ∈ (c p).e.source → Lift K A x
  near : ∀ p x (hx : x ∈ (c p).e.source), ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (c p).e.source,
    ∃ t : Γ, ∀ᶠ z in 𝓝 y, (L p y hy).label z = t • (L p x hx).label z
  move : ∀ p q r x y (hx : x ∈ (c p).e.source) (hy : y ∈ (c q).e.source),
    A.s.map r = (c p).e x → A.t.map r = (c q).e y →
    ∃ t : Γ, ∀ᶠ z in 𝓝 y, (L q y hy).label z = t • (L p x hx).label (Presentation.move c p q r z)

namespace Atlas

variable {K A} (d : Atlas K A)

def tensor : A.Tensor := fun p x => if h : x ∈ (d.c p).e.source then (d.L p x h).gramAt else 0

theorem tensor_eq {p : A.U.C} {x : A.V} (h : x ∈ (d.c p).e.source) :
    d.tensor p x = (d.L p x h).gramAt := dite_eq_left h

theorem germ {p : A.U.C} {x : A.V} (h : x ∈ (d.c p).e.source) :
    d.tensor p =ᶠ[𝓝 x] (d.L p x h).extended := by
  filter_upwards [(d.c p).e.open_source.mem_nhds h,(d.L p x h).near d.inj,d.near p x h]
    with y hy h₁ h₂
  exact (d.tensor_eq hy).trans (h₁ _ (h₂ hy)).symm

theorem derivative {p : A.U.C} {x : A.V} (h : x ∈ (d.c p).e.source) (v w : A.V) :
    fderiv ℝ (fun y => fundamental (d.tensor p) y v w) x =
      fderiv ℝ (fun y => fundamental (d.L p x h).extended y v w) x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [d.germ h] with y hy
  simp only [fundamental,hy]

def kahler : Algebraic.ClosedHermitianForm A where
  c := d.c
  g := d.tensor
  smooth p x hx := ((d.L p x hx).extended_smooth.congr_of_eventuallyEq (d.germ hx)).contDiffWithinAt
  hermitian p x hx v w := by
    rw [d.tensor_eq hx]
    exact (d.L p x hx).hermitian v w
  positive p x hx v hv := by
    rw [d.tensor_eq hx]
    exact (d.L p x hx).positive v hv
  closed p x hx v w u := by
    rw [dOmega,d.derivative hx,d.derivative hx,d.derivative hx]
    exact (d.L p x hx).extended_closed v w u
  invariant p q r x y hx hy hs ht v w := by
    obtain ⟨t,h⟩ := d.move p q r x y hx hy hs ht
    dsimp only
    rw [d.tensor_eq hx,d.tensor_eq hy]
    exact (d.L p x hx).compare d.inj (d.L q y hy) _ (move_point d.c hx hs ht)
      ((through d.c hx hy hs ht).hol.differentiableAt (by simp)) t h v w

end Atlas

end LeanK6.Divisibility.RootMetric
end
