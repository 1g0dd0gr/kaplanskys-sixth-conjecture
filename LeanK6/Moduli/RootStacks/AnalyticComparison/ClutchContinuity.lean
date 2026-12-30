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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchRegular
public import LeanK6.Moduli.RootStacks.Equations.GatherComplex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

variable {W : Affine} {u : Algebraic.Regular W (domain t s r)}
  {v : Algebraic.Regular W (Bundle.objects n r)}
  (p : Algebraic.Fibered.Lift (Bundled.atlasFamily n r) (inputs J r) u v)

theorem coefficient_polynomial (k : Moduli.Index n) :
    ∃ b : W.Coord, ∀ x : W.C, Affine.evaluate x b = coefficient J (p.app x) k := by
  obtain ⟨b,hb⟩ := coefficient_regular J (p.app W.universal) k
  refine ⟨b,fun x => ?_⟩
  have h := coefficient_along J (p.app W.universal) (Affine.evaluate x)
    (p.app (Affine.push (Affine.evaluate x) W.universal))
    (u.push_app _ _) (v.push_app _ _) (p.natural _ W.universal) k
  have a := (hb (Affine.evaluate x)).trans h
  rwa [Affine.push_evaluate] at a

theorem coefficient_continuous (k : Moduli.Index n) :
    Continuous (fun x : W.C => coefficient J (p.app x) k) := by
  obtain ⟨b,h⟩ := coefficient_polynomial J p k
  exact (Gather.continuous_evaluation b).congr h

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
