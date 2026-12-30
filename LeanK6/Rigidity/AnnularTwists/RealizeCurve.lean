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

public import LeanK6.Rigidity.AnnularTwists.Conjugate
public import LeanK6.Rigidity.AnnularTwists.Partition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude

namespace Spin

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

include h y in
theorem realize (C : LabeledCut p.length) :
    ∃ D : LabeledCut p.length, C.partition = D.partition ∧ cutClass p D ∈ dehnClasses p := by
  obtain ⟨B,z,d,g,b⟩ := ambient C.side
  have k (i : Fin p.length) : B (center (Start p) i) = (z.val.val i : TwoSphere) := b i
  have gap (i : Fin p.length) : i ∈ C.side ↔ B (center (Start p) i) ∈ Tube.disc := by
    rw [k,Tube.in_disc]
    exact ⟨fun hi => (g.small i hi).trans (by norm_num),fun hi => by
      by_contra n
      linarith [g.big i n]⟩
  have avoid (t : ℝ) (i : Fin p.length) :
      B.symm (Tube.mid t) ≠ (center (Start p) i : TwoSphere) := by
    intro he
    have u := OnePoint.coe_injective ((B.symm_apply_eq.mp he).trans (k i))
    have v := Tube.mid_norm t
    rw [u] at v
    by_cases hi : i ∈ C.side
    · linarith [g.small i hi]
    linarith [g.big i hi]
  have cl : IsClosed (Tube.poles B) := isClosed_singleton.insert _
  obtain ⟨A,f,sm,a,e,t,hd⟩ := (Tube.mid_simple B d).exists_twist p (by omega)
    avoid (Tube.poles B) cl (Tube.mid_avoids B)
  obtain ⟨D,s,eq⟩ := along_cut p h y f A a t
  refine ⟨D,?_,?_⟩
  · rcases Tube.identify e hd a s gap with u|u
    · rw [LabeledCut.partition,LabeledCut.partition,u]
    rw [LabeledCut.partition,LabeledCut.partition,u,compl_compl,Finset.pair_comm]
  rcases eq with v|v
  · exact ⟨f,A,sm,a,t,v⟩
  have w : (cutClass p D)⁻¹ ∈ dehnClasses p := ⟨f,A,sm,a,t,v⟩
  simpa only [inv_inv] using dehn_inverse p w

end Spin

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
