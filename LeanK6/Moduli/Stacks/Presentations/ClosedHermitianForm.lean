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

public import LeanK6.Moduli.Stacks.Presentations.Uniformize
public import LeanK6.Moduli.Stacks.Linearization.Fundamental

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open CategoryTheory Topology Set Filter Presentation
open scoped ContDiff Classical
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7000

structure ClosedHermitianForm (X : Presentation) where
  c : X.Charts
  g : X.Tensor
  smooth : ∀ p, ContDiffOn ℝ ∞ (g p) (c p).e.source
  hermitian : ∀ p, ∀ x ∈ (c p).e.source, ∀ v w,
    Inner.inner ℂ (g p x v) w = Inner.inner ℂ v (g p x w)
  positive : ∀ p, ∀ x ∈ (c p).e.source, ∀ v, v ≠ 0 → 0 < (Inner.inner ℂ (g p x v) v).re
  closed : ∀ p, ∀ x ∈ (c p).e.source, ∀ v w u, Linearization.dOmega (g p) x v w u = 0
  invariant : ∀ p q r x y, x ∈ (c p).e.source → y ∈ (c q).e.source →
    X.s.map r = (c p).e x → X.t.map r = (c q).e y → ∀ v w,
      let L := fderiv ℂ (move c p q r) y
      Inner.inner ℂ (g q y v) w = Inner.inner ℂ (g p x (L v)) (L w)

namespace ClosedHermitianForm

variable {X : Presentation} (k : ClosedHermitianForm X)

def inverse : X.Tensor := fun p z => (k.g p z).inverse

theorem preserves : Invariant k.c k.inverse :=
  fun p q r x y hx hy hs ht => Linearization.inverse_transform (k.positive q y hy)
    (k.positive p x hx) (k.invariant p q r x y hx hy hs ht)

theorem metric (p : X.U.C) : Linearization.ClosedHermitianMetric (k.g p) where
  smooth := ⟨_,(k.c p).e.open_source.mem_nhds (k.c p).source,k.smooth p⟩
  symm := ((k.c p).e.open_source.eventually_mem (k.c p).source).mono (k.hermitian p)
  posdef := ((k.c p).e.open_source.eventually_mem (k.c p).source).mono (k.positive p)
  closed := k.closed p 0 (k.c p).source

def charts : X.LinearCharts :=
  linearCharts k.c k.inverse k.preserves (fun p => (k.metric p).inverse)

def normal : Uniformization.Normal X.atlas := k.charts.uniformize

theorem analytic : Analytic X k.normal := k.charts.analytic

end ClosedHermitianForm

end LeanK6.Divisibility.Algebraic
end
