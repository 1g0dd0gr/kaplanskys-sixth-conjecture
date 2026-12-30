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

public import LeanK6.Rigidity.Cohomology.Geometry.MerDetect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The inclusion of an open chart induces a local image well defined up to conjugation by
a change of base path.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
namespace PointCollisions
variable {l t : ℕ}
open Sheet

open Atlas
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  {x y z : Y}

open CategoryTheory
attribute [local instance] Path.Homotopic.setoid

def arrow (a : Path x y) : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
  ⟨⟦a⟧,⟦a.symm⟧,
    show ⟦a.trans a.symm⟧ = ⟦Path.refl x⟧ from
      Quotient.sound ⟨(Path.Homotopy.reflTransSymm a).symm⟩,
    show ⟦a.symm.trans a⟧ = ⟦Path.refl y⟧ from
      Quotient.sound ⟨(Path.Homotopy.reflSymmTrans a).symm⟩⟩

def back (a : Path x y) : FundamentalGroup Y y ≃* FundamentalGroup Y x :=
  (arrow a).conj.symm

theorem back_loop (a : Path x y) (p : Path y y) :
    back a (PathClasses.loop p) = around a p := by
  rw [around,PathClasses.hom (Path.Homotopy.transAssoc _ _ _)]
  apply CategoryTheory.End.ext
  rfl

theorem around_join (a : Path x y) (b : Path y z) (p : Path z z) :
    around a ((b.trans p).trans b.symm) = around (a.trans b) p := by
  unfold around
  rw [Path.trans_symm]
  apply PathClasses.hom
  exact ((((Path.Homotopy.transAssoc a (b.trans p) b.symm).symm.hcomp
    (Path.Homotopy.refl _)).trans (Path.Homotopy.transAssoc _ _ _)).trans
    ((Path.Homotopy.transAssoc a b p).symm.hcomp (Path.Homotopy.refl _)))

theorem around_move (a b : Path x y) (p : Path y y) :
    ∃ g : FundamentalGroup Y x, g * around a p * g⁻¹ = around b p := by
  let g := PathClasses.loop (b.trans a.symm)
  have h := PathClasses.window_join b (Path.refl y) a p a
  have h' := PathClasses.window_join b p a (Path.refl y) b
  rw [PathClasses.hom (((Path.Homotopy.refl b).hcomp (Path.Homotopy.reflTrans p)).hcomp
      (Path.Homotopy.refl _)),
    PathClasses.hom ((Path.Homotopy.transRefl b).hcomp (Path.Homotopy.refl _))] at h
  rw [PathClasses.hom (((Path.Homotopy.refl b).hcomp (Path.Homotopy.transRefl p)).hcomp
      (Path.Homotopy.refl _)),
    PathClasses.hom ((Path.Homotopy.transRefl a).hcomp (Path.Homotopy.refl _))] at h'
  have e : PathClasses.loop (a.trans b.symm) = g⁻¹ := by
    rw [← PathClasses.symm,Path.trans_symm,Path.symm_symm]
  refine ⟨g⁻¹,?_⟩
  rw [around,around,h',h,e,inv_inv,mul_assoc]

theorem around_map {u v : Z} {f : Z → Y} (hf : Continuous f)
    (a : Path x (f u)) (b : Path u v) (p : Path v v) :
    back a ((push hf u) (around b p)) = around (a.trans (b.map hf)) (p.map hf) := by
  rw [around,push_loop,Path.map_trans,Path.map_trans,← Path.map_symm,back_loop,around_join]

theorem induce {S : Set Y} (u : S) (a : Path x u.val)
    (hc : IsPathConnected S) (b : Path x y) (p : Path y y) (hp : range p ⊆ S) :
    ∃ (l : FundamentalGroup S u) (g : FundamentalGroup Y x),
      g * back a ((push continuous_subtype_val u) l) * g⁻¹ = around b p := by
  have hy := hp p.source_mem_range
  let v : S := ⟨y,hy⟩
  letI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hc
  let c : Path u v := PathConnectedSpace.somePath u v
  let l : Path v v :=
    ⟨⟨fun t => ⟨p t, hp (mem_range_self t)⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩
  obtain ⟨g,e⟩ := around_move (a.trans (c.map continuous_subtype_val)) b p
  refine ⟨around c l,g,?_⟩
  rw [around_map]
  exact e

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
