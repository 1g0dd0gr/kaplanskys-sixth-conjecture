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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchRead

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

open SiteCover Bundled

variable {W : Affine} {u : Algebraic.Regular W (domain t s r)}
  {v : Algebraic.Regular W (Bundle.objects n r)}
  (p : Algebraic.Fibered.Lift (atlasFamily n r) (inputs J r) u v)

theorem readMatch_continuous :
    Continuous (fun w : W.C => pack (readMatch J (p.app w))) := by
  let e := (Affine.homeo (Bundle.objects t r) (Bundle.objects s r)).continuous.comp u.continuous
  have l := (realization t r).continuous.comp e.fst
  have h := (realization s r).continuous.comp e.snd
  refine RootSpace.arrows_continuous ((realization n r).continuous.comp v.continuous)
    ((Sew.object_continuous J).comp (l.prodMk h)) _ (fun k => ?_)
  exact (coefficient_continuous J p k).congr (fun w => (readMatch_scale J (p.app w) k).symm)

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
