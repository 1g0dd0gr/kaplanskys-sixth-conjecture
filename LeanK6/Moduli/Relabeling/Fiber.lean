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

public import LeanK6.Moduli.Relabeling.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open NormalizedBoundary LeanK6.PeriodMaps.Spheres
open Gerbe

namespace Action

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
variable (F : Action n r) (J : Join t s n a)
variable {X X' : On t r S} {Y Y' : On s r S}
variable {D : Cut n}
local notation "P" => project J r S
local notation "Q" => F.glue J S

open SiteCover RootSpace Orbifold Moduli.Grafted LeanK6.PeriodMaps
local notation "O" => complexPoint

namespace Banded
variable {F J} (G : F.Banded J D)
variable [hF : ∀ Z : Site, (F.lift Z).IsEquivalence]

theorem fiber_iff {x y : Pair t s r} (u v : input x ⟶ input y) :
    G.arrow x y ((F.glue J O).map u) = G.arrow x y ((F.glue J O).map v) ↔
      ∃! z, action J (input x).1 (input x).2 z ≫ u = v := by
  exact (G.arrow x y).injective.eq_iff.trans
    (G.fibers (X:=(input x).1) (Y:=(input x).2)
      (X':=(input y).1) (Y':=(input y).2) u v)

include G in
theorem fiber (x y : Pair t s r) (a : chartN J x ⟶ chartN J y) :
    ∃ u : input x ⟶ input y, (rotations J r).clutch (charge u) = a.val ∧
      ∀ v : input x ⟶ input y, (rotations J r).clutch (charge v) = a.val ↔
        ∃! z, action J (input x).1 (input x).2 z ≫ u = v := by
  obtain ⟨u,hu⟩ := G.arrow_onto x y a
  change G.arrow x y ((F.glue J O).map u) = a at hu
  refine ⟨u, (G.arrow_map u).symm.trans (congrArg Subtype.val hu),fun v => ?_⟩
  rw [← G.fiber_iff,hu,← G.arrow_map v]
  exact ⟨fun p => Subtype.ext p.symm,fun p => congrArg Subtype.val p.symm⟩

end Banded
end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
