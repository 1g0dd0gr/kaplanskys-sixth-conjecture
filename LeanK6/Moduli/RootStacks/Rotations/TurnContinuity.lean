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

public import LeanK6.Moduli.RootStacks.Rotations.TurnRoom

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open RootForms.Refinement
open CategoryTheory Orbifold RootSpace Moduli.RootCurve
open scoped CategoryTheory.Prod
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩
variable {C D : Tree 3}

variable [NeZero r]

section
variable {Y : Type} [TopologicalSpace Y] {p : Y → Stable 3 r}
    (h : ∀ y, p y ∈ C.vicinity) (a : Continuous p)

include a in
theorem reference_continuous (A : Distance 3) :
    Continuous (fun y => reference (h y) A) := by
  have b : Continuous fun y => (reference (h y) A : ℂ) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((refPivot C A).continuous (h y)).comp (f:=p) a.continuousAt
  refine Units.continuous_iff.mpr ⟨b,?_⟩
  exact (b.inv₀ fun y => (reference (h y) A).ne_zero).congr
    fun _ => (Units.val_inv_eq_inv_val _).symm

include a in
theorem ratios_continuous (i j : Fin 3) :
    Continuous (fun y => ratios (h y) i j) := by
  by_cases b : i = j
  · subst j
    simp only [ratios,array_diag]
    exact continuous_const
  simp only [ratios,array,dite_eq_left b]
  exact reference_continuous h a ⟨i,j,b⟩

theorem correction_continuous {u : Y → ArrayAt 3 ℂˣ} (b : ∀ i j, Continuous (fun y => u y i j))
    (k : Index 3) : Continuous (fun y => correction C (orientation r) (u y) k) := by
  let q : ArrayAt 3 (ContinuousMap Y ℂˣ) := fun i j => ⟨fun y => u y i j,b i j⟩
  let α : ArrayAt 3 (ContinuousMap Y ℂˣ) := fun i j => ContinuousMap.const Y (orientation r i j)
  refine (correction C α q k).continuous.congr fun y => ?_
  let ev : ContinuousMap Y ℂˣ →* ℂˣ := ⟨⟨fun f => f y,rfl⟩,fun _ _ => rfl⟩
  exact correction_map C α q ev k

include a in
theorem adjustRoot_continuous (k : Index 3) :
    Continuous (fun y => adjustRoot (h y) k) :=
  correction_continuous (u:=fun y => ratios (h y)) (ratios_continuous h a) k

end

theorem room_adjust (k : Index 3) :
    Continuous (fun z : Room 3 r => adjustRoot (belongs_base z) k) := by
  refine on_fixed (x:=Room.base) (y:=Room.base) Room.cont_base Room.cont_base ?_
  intro C D
  let Y := {z : Room 3 r // z.base.tree = C ∧ z.base.tree = D}
  let p (y : Y) := y.val.label.proj
  have h : ∀ y : Y, p y ∈ C.vicinity := fun y => by rw [← y.property.1];exact belongs_base _
  have a : Continuous p := Labelled.isCoveringMap.continuous.comp
    (Room.cont_label.comp continuous_subtypeVal)
  refine (adjustRoot_continuous h a k).congr ?_
  intro y
  have q : ∀ (C : Tree 3) (e : y.val.base.tree = C) (w : y.val.label.proj ∈ C.vicinity),
      adjustRoot w k = adjustRoot (belongs_base y.val) k := by
    intro C e w;subst C;rfl
  exact q _ y.property.1 (h y)

theorem room_continuous : Continuous (room (r:=r)) := by
  apply Room.continuous
  · exact object_continuous.comp Room.cont_base
  · exact turnover_continuous.comp Room.cont_label
  · have c : Continuous (fun z : RootSpace.Label 3 => (show RootSpace.Label 3 from flipTree z)) :=
      continuous_of_discreteTopology
    exact c.comp (continuous_tree.comp Room.cont_base)
  intro k
  refine ((Units.continuous_val.comp (room_adjust k)).mul
    (Sew.adjust_continuous (pick k))).congr fun z => ?_
  rw [room_scale]
  exact congrArg (fun a => _ * a) (aligned_scale z (pick k)).symm

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
