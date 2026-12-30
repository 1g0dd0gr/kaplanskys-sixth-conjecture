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

public import LeanK6.Rigidity.Cohomology.Atlas
public import LeanK6.Rigidity.Cohomology.Changes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The derived vanishing on the compactification implies vanishing for
the flat Čech cocycles on any chosen cover. This gives both directions
of the degree-one comparison used in the arithmetic application.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

open SNC LocalSystems.Edge

universe u v w
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 5000

variable {X Y V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {I : Type v}
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I) (j : C(X, Y))

theorem small_cover_of_derived (h : Subsingleton (First (directImage D j)))
    (W : Cover Y Y) : Subsingleton (LocalSystems.Edge.H1 D j W) := by
  apply (vanishes_iff D j W).mpr
  intro f hf
  let U (a : Y) : Opens Y := ⟨W.O a, W.op a⟩
  have cover : ⊤ ≤ iSup U := by
    intro y _
    exact Opens.mem_iSup.mpr (W.fills y)
  let s (a b : Y) : SNC.sections D (j ⁻¹' (W.O a ∩ W.O b)) :=
    ⟨fun x => f a b x.val, f a b, hf.flat a b, fun _ => rfl⟩
  let c : Pair (directImage D j) U := fun a b => s a b
  have hc : Closed (directImage D j) U c := by
    intro a b d L ha hb hd
    apply Subtype.ext
    funext x
    exact hf.chain a b d x.val (ha x.property) (hb x.property) (hd x.property)
  obtain ⟨v, hv⟩ := coboundary_of_first h cover hc
  let t (a : Y) : SNC.sections D (j ⁻¹' W.O a) := v a
  choose g hg e using fun a => (t a).property
  refine ⟨g, hg, ?_⟩
  intro a b x ha hb
  have r := congrArg (fun z : SNC.sections D (j ⁻¹' (W.O a ∩ W.O b)) =>
    z.val ⟨x, ha, hb⟩) (hv a b)
  exact r.trans (congrArg₂ (· - ·) (e a ⟨x, ha⟩) (e b ⟨x, hb⟩))

/-- The index type can be arbitrary. Refine by a neighborhood for
each point, then descend the primitive to the original cover. -/
theorem cover_of_derived (h : Subsingleton (First (directImage D j)))
    {L : Type w} (W : Cover Y L) : Subsingleton (LocalSystems.Edge.H1 D j W) := by
  apply (vanishes_iff D j W).mpr
  intro c hc
  choose r hr using W.fills
  let T : Cover Y Y := ⟨fun y => W.O (r y), fun y => W.op (r y), fun y => ⟨y, hr y⟩⟩
  have small : Changes D j T (fun a b => c (r a) (r b)) :=
    ⟨fun a b => hc.flat _ _, fun a b d => hc.chain _ _ _⟩
  exact hc.inject (T.pull j) r (fun _ => Set.Subset.rfl)
    ((vanishes_iff D j T).mp (small_cover_of_derived D j h T) _ small)

theorem derived_iff_cover :
    Subsingleton (First (directImage D j)) ↔
      ∀ W : Cover Y Y, Subsingleton (LocalSystems.Edge.H1 D j W) :=
  ⟨fun h => cover_of_derived D j h, derived_of_cover D j⟩

end LeanK6.PeriodMaps.Sphere.Geo.Derived
