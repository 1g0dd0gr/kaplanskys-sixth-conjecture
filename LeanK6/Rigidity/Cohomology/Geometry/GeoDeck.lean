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

public import Mathlib.Topology.Covering.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A finite free action by homeomorphisms gives a covering. The right
action convention agrees with the order of multiplication in π₁.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

structure Deck {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (q : Y → X) (G : Type*) [Group G] where
  onto : Function.Surjective q
  cont : Continuous q
  op : IsOpenMap q
  move : G → Y ≃ₜ Y
  mul : ∀ g h y, move (g*h) y = move h (move g y)
  one : ∀ y, move 1 y = y
  free : ∀ g y, move g y = y → g = 1
  orbit : ∀ y z, q y = q z ↔ ∃ g, move g y = z

namespace Deck
variable {Y X G : Type*} [TopologicalSpace Y] [TopologicalSpace X] [Group G]
  {q : Y → X} (A : Deck q G)


theorem move_eq (g : G) (y : Y) : q (A.move g y) = q y :=
  ((A.orbit _ _).mpr ⟨g,rfl⟩).symm

theorem cancel {y : Y} {g h : G} (eq : A.move g y = A.move h y) : g = h := by
  apply mul_inv_eq_one.mp
  apply A.free _ y
  rw [A.mul,eq,← A.mul,mul_inv_cancel,A.one]

def Slice (U : Set Y) : Prop :=
  ∀ g y, y ∈ U → A.move g y ∈ U → g = 1

theorem disjoint_neighborhood [T2Space Y] (y : Y) (g : G) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, A.move g z ∈ U → g = 1 := by
  by_cases hg : g = 1
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ => hg⟩
  obtain ⟨S,T,hS,hT,hy,hm,h⟩ := t2_separation (show y ≠ A.move g y from
    fun e => hg (A.free _ _ e.symm))
  exact ⟨S ∩ (A.move g) ⁻¹' T,hS.inter (hT.preimage (A.move g).continuous),
    ⟨hy,hm⟩,fun _ hx hx' => (Set.disjoint_left.mp h hx'.1 hx.2).elim⟩

theorem slice_neighborhood [Finite G] [T2Space Y] (y : Y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ A.Slice U := by
  choose U ho hU h using A.disjoint_neighborhood y
  exact ⟨⋂ g, U g,isOpen_iInter_of_finite ho,mem_iInter.mpr hU,
    fun g z hz hz' => h g z (mem_iInter.mp hz g) (mem_iInter.mp hz' g)⟩

theorem injective {U : Set Y} (h : A.Slice U) : InjOn q U := by
  intro x hx y hy eq
  obtain ⟨g,rfl⟩ := (A.orbit x y).mp eq
  rw [h g x hx hy,A.one]

theorem sheet {U : Set Y} (h : A.Slice U) (ho : IsOpen U) :
    ∃ b : U ≃ₜ q '' U, ∀ y, (b y).val = q y.val := by
  let f : U → q '' U := fun y => ⟨q y.val,y.val,y.property,rfl⟩
  have hb : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (A.injective h x.property y.property (congrArg Subtype.val eq))
    · rintro ⟨_,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  have hc : Continuous f := (A.cont.comp continuous_subtype_val).subtype_mk _
  have hp : IsOpenMap f := (A.op.restrict ho).codRestrict _
  exact ⟨Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective f hb) hc hp,fun _ => rfl⟩

end Deck
end LeanK6.PeriodMaps.Sphere.Geo
