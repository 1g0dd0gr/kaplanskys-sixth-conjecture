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

public import LeanK6.Rigidity.SphereActions.Patch
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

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

open Topology Filter Set FundamentalGroupoid
open scoped unitInterval

namespace Universal

variable {X : Type u} [TopologicalSpace X]

abbrev Route (x y : X) := FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y

def arc {x y : X} (p : Path x y) : Route x y := fromPath ⟦p⟧

theorem arc_trans {x y z : X} (p : Path x y) (q : Path y z) :
    arc (p.trans q) = arc p ≫ arc q := rfl

theorem inside {U : Set X} (hu : SimplyConnectedSpace U) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : arc p = arc q := by
  have hx := (show JoinedIn U x y from ⟨p,hp⟩).source_mem
  have hy := (show JoinedIn U x y from ⟨p,hp⟩).target_mem
  let lift (w : Path x y) (hw : ∀ t, w t ∈ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ := {
    toFun := fun t => ⟨w t,hw t⟩
    continuous_toFun := w.continuous.subtype_mk hw
    source' := Subtype.ext w.source
    target' := Subtype.ext w.target }
  have e := (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))
  exact _root_.Quotient.sound e

structure Regions (X : Type u) [TopologicalSpace X] where
  U : X → Set X
  mem : ∀ x, x ∈ U x
  opens : ∀ x, IsOpen (U x)
  simple : ∀ x, SimplyConnectedSpace (U x)

namespace Regions

variable (R : Regions X)

theorem joined {i x : X} (h : x ∈ R.U i) : JoinedIn (R.U i) i x := by
  have := R.simple i
  exact (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).joinedIn i (R.mem i) x h

variable [PathConnectedSpace X]

open Classical in
def link (i x : X) : Path i x :=
  if h : x ∈ R.U i then (R.joined h).somePath else PathConnectedSpace.somePath _ _

theorem link_inside {i x : X} (h : x ∈ R.U i) (t : I) : R.link i x t ∈ R.U i := by
  rw [link,dite_eq_left h]
  exact (R.joined h).somePath_mem t

theorem link_extend {i x y : X} (p : Path x y) (hp : ∀ t, p t ∈ R.U i) :
    arc (R.link i x) ≫ arc p = arc (R.link i y) := by
  have e : JoinedIn (R.U i) x y := ⟨p,hp⟩
  rw [← arc_trans]
  refine inside (R.simple i) _ _ ?_ (R.link_inside e.target_mem)
  intro t
  have ht := Set.mem_range_self (f := (R.link i x).trans p) t
  rw [Path.trans_range] at ht
  rcases ht with ⟨u,hu⟩|⟨u,hu⟩
  · exact hu ▸ R.link_inside e.source_mem u
  · exact hu ▸ hp u

variable (b : X)

def reference (i x : X) : Route b x :=
  arc (PathConnectedSpace.somePath b i) ≫ arc (R.link i x)

theorem extend {i x y : X} (p : Path x y) (hp : ∀ t, p t ∈ R.U i) :
    R.reference b i x ≫ arc p = R.reference b i y := by
  rw [reference,reference,Category.assoc,R.link_extend p hp]

def turn (i j x : X) : Route b b :=
  R.reference b i x ≫ Groupoid.inv (R.reference b j x)

theorem turn_self (i x : X) : R.turn b i i x = 𝟙 _ := Groupoid.comp_inv _

theorem turn_comp (i j k x : X) :
    R.turn b i j x ≫ R.turn b j k x = R.turn b i k x := by
  simp only [turn,Category.assoc,Groupoid.inv_eq_inv,IsIso.inv_hom_id_assoc]

theorem turn_eq {i j x y : X} (h : JoinedIn (R.U i ∩ R.U j) x y) :
    R.turn b i j y = R.turn b i j x := by
  obtain ⟨p,hp⟩ := h
  have e := R.extend b (i := i) p (fun t => (hp t).1)
  have f := R.extend b (i := j) p (fun t => (hp t).2)
  rw [turn,turn,← e,← f]
  simp only [Groupoid.inv_eq_inv,IsIso.inv_comp,Category.assoc,IsIso.hom_inv_id_assoc]

variable [LocallyPathConnectedSpace X]

theorem turn_near {i j x : X} (hi : x ∈ R.U i) (hj : x ∈ R.U j) :
    ∀ᶠ y in 𝓝 x, R.turn b i j y = R.turn b i j x := by
  filter_upwards [pathComponentIn_mem_nhds
    (((R.opens i).inter (R.opens j)).mem_nhds ⟨hi,hj⟩)] with y hy
  exact R.turn_eq b hy

def cover : FiberBundleCore X X (Spheres.Discrete (Route b b)) where
  baseSet := R.U
  isOpen_baseSet := R.opens
  indexAt := id
  mem_baseSet_at := R.mem
  coordChange i j x v := (show Route b b from v) ≫ R.turn b i j x
  coordChange_self i x _ v := by
    change (show Route b b from v) ≫ R.turn b i i x = (show Route b b from v)
    rw [R.turn_self,Category.comp_id]
  continuousOn_coordChange i j := by
    rintro ⟨x,v⟩ ⟨⟨hi,hj⟩,-⟩
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (show Spheres.Discrete (Route b b) from
      (show Route b b from v) ≫ R.turn b i j x))).congr
    have a := (continuous_fst (X := X) (Y := Spheres.Discrete (Route b b))).tendsto
      (x,v) |>.eventually (R.turn_near b hi hj)
    have d := (continuous_snd (X := X) (Y := Spheres.Discrete (Route b b))).tendsto
      (x,v) |>.eventually ((isOpen_discrete {v}).mem_nhds rfl)
    filter_upwards [a,d] with z hz eq
    change z.2 = v at eq
    change (show Route b b from v) ≫ R.turn b i j x =
      (show Route b b from z.2) ≫ R.turn b i j z.1
    rw [eq,hz]
  coordChange_comp i j k x _ v := by
    change ((show Route b b from v) ≫ R.turn b i j x) ≫ R.turn b j k x =
      (show Route b b from v) ≫ R.turn b i k x
    rw [Category.assoc,R.turn_comp]

end Regions

end Universal

end LeanK6.Divisibility.Orbifold
end
