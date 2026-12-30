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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoCover
public import LeanK6.Rigidity.Cohomology.Atlas.Products
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Lifts of loops to paths between specific points of a fiber. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open scoped unitInterval
open LeanK6.PeriodMaps.Atlas.PathClasses
attribute [local instance] Path.Homotopic.setoid
variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {q : Y → X}

def push (hc : Continuous q) (x : Y) : FundamentalGroup Y x →* FundamentalGroup X (q x) where
  toFun g := pack ((unpack g).map ⟨q,hc⟩)
  map_one' := CategoryTheory.End.ext rfl
  map_mul' g h := by
    obtain ⟨p,rfl⟩ := onto g
    obtain ⟨r,rfl⟩ := onto h
    rw [← Atlas.PathClasses.trans]
    change loop ((r.trans p).map hc) = loop (p.map hc) * loop (r.map hc)
    rw [Path.map_trans,Atlas.PathClasses.trans]

@[simp] theorem push_loop (hc : Continuous q) (x : Y) (p : Path x x) :
    push hc x (loop p) = loop (p.map hc) := rfl

theorem loop_eq {x : X} {p r : Path x x} : loop p = loop r ↔ p.Homotopic r := by
  constructor
  · intro h
    exact Quotient.exact (congrArg unpack h)
  · rintro ⟨h⟩
    exact hom h

namespace Deck
variable {G : Type*} [Group G]
  (A : Deck q G)


def Ends (x : Y) (p : Path (q x) (q x)) (g : G) : Prop :=
  ∃ u : Path x (A.move g x), ∀ t, q (u t) = p t

variable {x : Y} {p r : Path (q x) (q x)} {g h : G}

theorem Ends.mul (hp : A.Ends x p g) (hr : A.Ends x r h) :
    A.Ends x (r.trans p) (g*h) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hr
  let u' : Path (A.move h x) (A.move (g*h) x) :=
    (u.map (A.move h).continuous).cast rfl (A.mul g h x)
  have hu' (t : I) : q (u' t) = p t := (A.move_eq h (u t)).trans (hu t)
  refine ⟨v.trans u',?_⟩
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact hv _
  · exact hu' _

theorem Ends.one (x : Y) : A.Ends x (Path.refl (q x)) 1 :=
  ⟨(Path.refl x).cast rfl (A.one x),fun _ => rfl⟩

variable [Finite G] [T2Space Y]

theorem exists_ends (x : Y) (p : Path (q x) (q x)) : ∃ g, A.Ends x p g := by
  obtain ⟨u,hu,h0⟩ := A.covering.exists_path_lifts p.toContinuousMap x p.source
  have eq : q x = q (u 1) := (congrFun hu 1 |>.trans p.target).symm
  obtain ⟨g,hg⟩ := (A.orbit x _).mp eq
  exact ⟨g,⟨u,h0,hg.symm⟩,fun t => congrFun hu t⟩

theorem Ends.unique (hp : A.Ends x p g) (hr : A.Ends x r h) (eq : p.Homotopic r) :
    g = h := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hr
  have h₁ := (A.covering.eq_liftPath_iff' (Γ:=u.toContinuousMap) (γ:=p.toContinuousMap)
    p.source).mpr ⟨funext hu,u.source⟩
  have h₂ := (A.covering.eq_liftPath_iff' (Γ:=v.toContinuousMap) (γ:=r.toContinuousMap)
    r.source).mpr ⟨funext hv,v.source⟩
  have e := A.covering.liftPath_apply_one_eq_of_homotopicRel
    (γ₀:=p.toContinuousMap) (γ₁:=r.toContinuousMap) eq x p.source r.source
  rw [← h₁,← h₂] at e
  exact A.cancel (u.target.symm.trans (e.trans v.target))

end Deck
end LeanK6.PeriodMaps.Sphere.Geo
