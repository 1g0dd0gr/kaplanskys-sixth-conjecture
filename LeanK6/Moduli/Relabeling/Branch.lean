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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Boundary
public import LeanK6.Moduli.Relabeling.Lift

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

open NormalizedBoundary
variable {D E : Cut m}
variable {W W' : Section (roots m r) S}

def ZeroAt (D : Cut m) (x : Framed m r S) : Prop :=
  x.value.sectionVal (.inr D) = 0

omit [NeZero r] in
theorem zero_transfer {x y : Framed m r S} (p : x ⟶ y) (D : Cut m) :
    ZeroAt D x ↔ ZeroAt D y := by
  unfold ZeroAt
  rw [← p.sections]
  exact ⟨fun h => (p.scale (.inr D)).isUnit.mul_left_cancel (h.trans (mul_zero _).symm),
    fun h => by rw [h,mul_zero]⟩

theorem fixed_vanishes (D : Cut m) (W : Section (roots m r) S) :
    Fixed D W ↔ Universal.Vanishes D W :=
  (fixed_iff D W).trans (Universal.vanishes_iff D W).symm

theorem vanishes_of_cover (P : Sieve S) (l : P ∈ etaleTopology S)
    (a : ∀ {T : Site} (f : T ⟶ S) (h : W.domain f), P f → ZeroAt D (frame (W.obj f h))) :
    Universal.Vanishes D W := by
  intro T f h
  refine Frame.Transport.unique_scalar (etaleTopology.pullback_stable f l) _ _ (fun g hg => ?_)
  rw [map_zero]
  exact (zero_transfer (reset (W.obj f h) g ≫ frameHom _ _ (W.change f h g)) D).mpr
    (a (g ≫ f) _ hg)

theorem fixed_map (p : W ⟶ W') (h : Fixed D W) : Fixed D W' :=
  (fixed_vanishes D _).mpr (Universal.Vanishes.change ((fixed_vanishes D _).mp h) p)

theorem fixed_transport (p : W ⟶ W') (D : Cut m) : Fixed D W ↔ Fixed D W' :=
  ⟨fixed_map p,fixed_map (inv p)⟩

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
