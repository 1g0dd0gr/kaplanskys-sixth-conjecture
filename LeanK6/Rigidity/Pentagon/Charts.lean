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

public import LeanK6.Rigidity.Pentagon.Smooth
public import LeanK6.Rigidity.Pentagon.Normalized
public import LeanK6.Moduli.RootStacks.Atlases.Change

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open RootSpace Orbifold

variable [Fact (2 ≤ m)] {p : Labelled m r} {C D : Tree m}
local notation "hm" => (Fact.out : 2 ≤ m)

theorem comparison_label (a : p.proj ∈ C.vicinity) (b : p.proj ∈ D.vicinity)
    (hp : p.proj ∈ chamber m r) :
    pathEquiv (room p a) (room p b) (jump (comparison a b hp)) = 1 := by
  rw [path_jump,comparison_eq]
  exact congrArg Subtype.val ((Room.decode _ _).symm_apply_apply (identityLabel a b))

def transport (x y : Room m r) (u : RootSpace.point x.base ⟶ RootSpace.point y.base) :
    rootPoint x.label.proj ⟶ rootPoint y.label.proj :=
  RootSpace.toCurves.preimage (shift x ≫ u ≫ Groupoid.inv (shift y))

theorem transport_label (x y : Room m r) (u : RootSpace.point x.base ⟶ RootSpace.point y.base) :
    root_paths hm x.label y.label (transport x y u) = pathEquiv x y u := by
  have eq : transport x y u =
      (rootModel hm).map (modelEdge x.label y.label (pathEquiv x y u)) := by
    apply RootSpace.toCurves.map_injective
    rw [transport,Functor.map_preimage,to_model,← Category.assoc,← all_paths]
    simp
  rw [eq,root_model_map]

theorem specialization (a : p.proj ∈ C.vicinity) (b : p.proj ∈ D.vicinity)
    (hp : p.proj ∈ chamber m r) {y : Room m r} (γ : Path (room p b) y)
    (δ : Path p y.label) :
    transport (room p a) y (jump (comparison a b hp) ≫ RootSpace.arc γ) =
      rootSegment ((Path.Homotopic.Quotient.mk δ).map (rootForget m r)) := by
  apply (root_paths hm p y.label).injective
  refine (transport_label (room p a) y _).trans ?_
  rw [root_segment_one,path_comp _ (room p b),comparison_label,path_arc,one_mul]

variable (m r)

abbrev tree : Tree m := reconstruct (vertex r m)

omit [Fact (2 ≤ m)] in
theorem labels_in_chart (t : I) : (labels m r t).proj ∈ (tree m r).vicinity := by
  rcases t.property.1.eq_or_lt with h|h
  · rw [show t = 0 from Subtype.ext h.symm,labels_zero]
    exact around _
  rw [labels_positive h]
  exact smooth_locus _ _

omit [Fact (2 ≤ m)] in
theorem labels_on_chamber (t : I) : (labels m r t).proj ∈ chamber m r := by
  rw [show (labels m r t).proj = (sphere m r t).val from lifted_proj _]
  exact (sphere m r t).property

def initial : Room m r :=
  room (labels m r 1) (around _)

def frame (t : I) : Room m r :=
  room (labels m r t) (labels_in_chart m r t)

def reframe : (initial m r).base ⟶ (frame m r 1).base :=
  comparison (around _) (labels_in_chart m r 1) (labels_on_chamber m r 1)

def inwardPath : Path (frame m r 1) (frame m r 0) :=
  Path.symm ⟨⟨frame m r,room_continuous (labels m r).continuous (labels_in_chart m r)⟩,rfl,rfl⟩

def segment : Path (labels m r 1) (labels m r 0) :=
  Path.symm ⟨labels m r,rfl,rfl⟩

def throughCharts : rootPoint (labels m r 1).proj ⟶ rootPoint (labels m r 0).proj :=
  transport (initial m r) (frame m r 0) (jump (reframe m r) ≫ RootSpace.arc (inwardPath m r))

theorem throughCharts_eq :
    throughCharts m r = rootSegment
      ((Path.Homotopic.Quotient.mk (segment m r)).map (rootForget m r)) :=
  specialization (around _) (labels_in_chart m r 1) (labels_on_chamber m r 1)
    (inwardPath m r) (segment m r)

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
