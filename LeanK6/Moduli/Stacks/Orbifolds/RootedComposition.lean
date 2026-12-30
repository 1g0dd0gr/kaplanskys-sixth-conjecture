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

public import LeanK6.Moduli.Stacks.Orbifolds.RootedEndpoint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Spheres Moduli
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r]

local instance root_moving : ContinuousConstSMul (rooted m r).group (rooted m r).space :=
  inferInstanceAs (ContinuousConstSMul (Gauge m r) (Stable m r))

def rootRotate (g : Gauge m r) : C(Stable m r, Stable m r) :=
  ⟨rotate g,continuous_const_smul g⟩

theorem root_slide {x y : Stable m r} (g : Gauge m r) (γ : Path.Homotopic.Quotient x y) :
    rootJump g rfl ≫ rootSegment γ = rootSegment (γ.map (rootRotate g)) ≫ rootJump g rfl := by
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  let p := γ.map (Action.chartHomeo (rooted m r)).symm.continuous
  exact ((rootAtlas m r).square (p.map (Action.coordinate_continuous (rooted m r) g))).symm

theorem root_segments {x y z : Stable m r} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) :
    rootSegment γ ≫ rootSegment δ = rootSegment (γ.trans δ) := by
  let f := (Action.chartHomeo (rooted m r)).symm.toContinuousMap
  have h : (γ.trans δ).map f = (γ.map f).trans (δ.map f) :=
    (FundamentalGroupoid.map f).map_comp
      (FundamentalGroupoid.fromPath γ) (FundamentalGroupoid.fromPath δ)
  unfold rootSegment
  rw [← Atlas.segment_trans,← h]

theorem root_jumps (g h : Gauge m r) (z : Stable m r) :
    rootJump g rfl ≫ rootJump h rfl = rootJump (g*h) (rotate_mul g h z) :=
  ((rootAtlas m r).jump_comp
    (Action.arrow (rooted m r) g (Action.shift (rooted m r) h ⟨z⟩))
    (Action.arrow (rooted m r) h ⟨z⟩)).symm

theorem root_read_comp {x y z : Stable m r} (g h : Gauge m r)
    (γ : Path.Homotopic.Quotient x (rotate g y)) (δ : Path.Homotopic.Quotient y (rotate h z)) :
    (rootSegment γ ≫ rootJump g rfl) ≫ (rootSegment δ ≫ rootJump h rfl) =
      rootSegment ((γ.trans (δ.map (rootRotate g))).cast rfl (rotate_mul g h z)) ≫
        rootJump (g*h) rfl := by
  rw [Category.assoc,← Category.assoc (rootJump g rfl),root_slide,
    Category.assoc,root_jumps,← Category.assoc,root_segments]
  have eq := root_path_cast (g*h)
    ((γ.trans (δ.map (rootRotate g))).cast rfl (rotate_mul g h z)) (rotate_mul g h z).symm
  rw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl] at eq
  exact eq

theorem root_paths_change (hm : 2 ≤ m) (p q : Labelled m r) (a b : Twisted m r)
    (u : rootPoint p.proj ⟶ rootPoint q.proj) :
    root_paths hm (a • p) (b • q)
      (rootJump (turns m r a) (rotate_turns a p) ≫ u ≫
        rootJump (turns m r b⁻¹) ((rotate_turns b⁻¹ (b • q)).trans
          (congrArg Bundle.TotalSpace.proj (inv_smul_smul b q)))) =
      a * root_paths hm p q u * b⁻¹ := by
  rw [root_paths_comp hm (a • p) p (b • q),root_paths_comp hm p q (b • q),
    root_jump hm a (rfl : a • p = a • p),root_jump hm b⁻¹ (inv_smul_smul b q),mul_assoc]

end LeanK6.Divisibility.Orbifold
end
