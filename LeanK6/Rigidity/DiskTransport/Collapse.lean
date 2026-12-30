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

public import LeanK6.Moduli.MarkedSpheres.Plumbing
public import LeanK6.Moduli.Stacks.Orbifolds.RootedComposition
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

structure Square (x : Stable m r) (g : Gauge m r) where
  point : C(I × I, Stable m r)
  zero : ∀ t, point (0,t) = x
  ends : ∀ s, rotate g (point (s,0)) = point (s,1)

namespace Square
variable {x : Stable m r} {g : Gauge m r} (H : Square x g)

def base : Stable m r := H.point (1,0)

def start : Path x H.base :=
  ⟨⟨fun s => H.point (s,0),H.point.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    H.zero 0,rfl⟩

def finish : Path x (H.point (1,1)) :=
  ⟨⟨fun s => H.point (s,1),H.point.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    H.zero 1,rfl⟩

def rim : Path H.base (H.point (1,1)) :=
  ⟨⟨fun t => H.point (1,t),H.point.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    rfl,rfl⟩

theorem triangle :
    (Path.Homotopic.Quotient.mk H.start).trans (Path.Homotopic.Quotient.mk H.rim) = (Path.Homotopic.Quotient.mk H.finish) := by
  let f (s : I) : Path (s,(0:I)) (s,1) :=
    ⟨⟨fun t => (s,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  let k (t : I) : Path ((0:I),t) (1,t) :=
    ⟨⟨fun s => (s,t),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  let : ContractibleSpace I :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  have h := SimplyConnectedSpace.paths_homotopic ((k 0).trans (f 1)) ((f 0).trans (k 1))
  have q := congrArg (fun u : Path.Homotopic.Quotient ((0:I), (0:I)) (1,1) =>
    (u.map H.point).cast (H.zero 0).symm rfl) (Path.Homotopic.Quotient.eq.mpr h)
  rw [← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast,← Path.Homotopic.Quotient.mk_cast,
    Path.map_trans,Path.map_trans,Path.cast_trans _ _ _ rfl,Path.cast_trans _ _ _ (H.zero 1).symm,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans] at q
  have e : ((f 0).map H.point.continuous).cast (H.zero 0).symm (H.zero 1).symm =
      Path.refl x := Path.ext (funext H.zero)
  rw [e,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.refl_trans] at q
  exact q

theorem slide {a b u v : Stable m r} (g : Gauge m r) (p : Path a b) (q : Path u v)
    (left : rotate g a = u) (right : rotate g b = v)
    (h : ∀ s, rotate g (p s) = q s) :
    rootSegment (Path.Homotopic.Quotient.mk q) ≫ rootJump g right = rootJump g left ≫ rootSegment (Path.Homotopic.Quotient.mk p) := by
  subst u v
  have e : q = p.map (rootRotate g).continuous := Path.ext (funext fun s => (h s).symm)
  subst q
  exact (root_slide g (Path.Homotopic.Quotient.mk p)).symm

def motion : rootPoint H.base ⟶ rootPoint H.base :=
  rootSegment (Path.Homotopic.Quotient.mk H.rim) ≫ rootJump g (H.ends 1)

def transported : rootPoint x ⟶ rootPoint x :=
  rootSegment (Path.Homotopic.Quotient.mk H.start) ≫ H.motion ≫ Groupoid.inv (rootSegment (Path.Homotopic.Quotient.mk H.start))

theorem specializes (fixed : rotate g x = x) :
    H.transported = rootJump g fixed := by
  rw [transported,motion,← Category.assoc,← Category.assoc,root_segments,H.triangle,
    slide g H.start H.finish fixed (H.ends 1) H.ends,Category.assoc,
    Groupoid.comp_inv,Category.comp_id]

end Square

end LeanK6.Divisibility.RootForms.Collar
end
