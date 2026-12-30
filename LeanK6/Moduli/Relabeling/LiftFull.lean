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

public import LeanK6.Moduli.Relabeling.LiftOutput
public import LeanK6.Moduli.Relabeling.LiftSolve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 68000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

variable (e : ∀ S : Site, (F.app S).IsEquivalence) (X Y : Section (roots m r) S)

def common : Sieve S := ((F.lift S).obj X).domain ⊓ ((F.lift S).obj Y).domain

theorem common_cover : F.common X Y ∈ etaleTopology S :=
  etaleTopology.intersection_covering ((F.lift S).obj X).cover ((F.lift S).obj Y).cover

variable (p : (F.lift S).obj X ⟶ (F.lift S).obj Y)

def localBack : X.Partial Y (F.common X Y) where
  app {T} f _ _ h := F.solve (e T) (F.link X f h.1) (F.link Y f h.2) (𝟙 T) (p.app f h.1 h.2)
  natural {T U} f hx hy h g := by
    let k := (F.common X Y).downward_closed h g
    have a := (F.solved (e T) (F.link X f h.1) (F.link Y f h.2) (𝟙 T) (p.app f h.1 h.2)).comp
      (F.link_change Y f h.2 g)
    have b := (F.link_change X f h.1 g).comp
      (F.solved (e U) (F.link X (g ≫ f) k.1) (F.link Y (g ≫ f) k.2) (𝟙 U) (p.app (g ≫ f) k.1 k.2))
    rw [p.natural] at a
    rw [Atlas.unit,Atlas.unit] at b
    exact a.left b (e U)

def back : X ⟶ Y := (F.localBack e X Y p).global (F.common_cover X Y)

theorem back_square (f : T ⟶ S) (h : F.common X Y f) :
    F.Square (F.link X f h.1) (F.link Y f h.2) (𝟙 T)
      ((F.back e X Y p).app f (F.input X f h.1) (F.input Y f h.2)) (p.app f h.1 h.2) := by
  rw [back,Section.Partial.global_app _ _ _ _ _ h]
  exact F.solved (e T) (F.link X f h.1) (F.link Y f h.2) (𝟙 T) (p.app f h.1 h.2)

def lift_full (S : Site) : (F.lift S).FullyFaithful where
  preimage {X Y} p := F.back e X Y p
  map_preimage {X Y} p := by
    refine Section.Hom.ext fun f hx hy => ?_
    exact (F.link_map X Y (F.back e X Y p) f hx hy).right (F.back_square e X Y p f ⟨hx,hy⟩)
  preimage_map {X Y} p := by
    refine Section.Hom.ext_cover (F.common_cover X Y) (fun {T} f _ _ h => ?_)
    exact (F.back_square e X Y ((F.lift S).map p) f h).left
      (F.link_map X Y p f h.1 h.2) (e T)

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

