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

public import LeanK6.Moduli.Stacks.Uniformization.Lift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ξ : C(V,A.Obj)} {η : C(W,A.Obj)} {U : Set W} {φ : W → V}

theorem same_iff (p : o ⟶ x) (q : o ⟶ y) :
    arrive p = arrive q ↔ ∃ a : A.point x ⟶ A.point y, p ≫ A.jump a = q := by
  rw [same]
  exact exists_congr fun _ => (IsIso.inv_comp_eq _).trans eq_comm

structure Changes (A : Orbifold.Atlas) (ξ : C(V,A.Obj)) (η : C(W,A.Obj))
    (U : Set W) (φ : W → V) where
  path : IsPathConnected U
  cont : ContinuousOn φ U
  app : ∀ z, z ∈ U → (ξ (φ z) ⟶ η z)
  continuous : Continuous fun z : U => (⟨_,_,app z.val z.property⟩ : Orbifold.Arrow A.Obj)

theorem Changes.square (D : Changes A ξ η U φ) {s t : W} (hs : s ∈ U) (ht : t ∈ U) :
    (chart (A:=A) ξ).edge (φ s) (φ t) ≫ A.jump (D.app t ht) =
      A.jump (D.app s hs) ≫ (chart (A:=A) η).edge s t := by
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp D.path
  let p := PathConnectedSpace.somePath (⟨s,hs⟩ : U) (⟨t,ht⟩ : U)
  let h : Continuous (fun a : U => φ a.val) := continuousOn_iff_continuous_domRestrict.mp D.cont
  rw [chart_edge ξ (p.map h),chart_edge η (p.map continuous_subtypeVal)]
  exact A.square (p.map D.continuous)

theorem Changes.move (D : Changes A ξ η U φ) {s t : W} (hs : s ∈ U) (ht : t ∈ U)
    {p : o ⟶ A.vertex (ξ (φ s))} {q : o ⟶ A.vertex (η s)}
    (e : p ≫ A.jump (D.app s hs) = q) :
    (p ≫ (chart (A:=A) ξ).edge (φ s) (φ t)) ≫ A.jump (D.app t ht) =
      q ≫ (chart (A:=A) η).edge s t := by
  rw [Category.assoc,D.square hs ht,← Category.assoc,e]

end LeanK6.Divisibility.Uniformization
end

