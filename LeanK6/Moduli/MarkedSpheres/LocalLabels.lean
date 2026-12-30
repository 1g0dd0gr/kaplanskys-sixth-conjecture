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

public import LeanK6.Moduli.MarkedSpheres.ArrowFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve
variable {Y : Type*} [TopologicalSpace Y] [NeZero r] (hm : 2 ≤ m)

theorem labelled_match {C D : Tree m} {p q : Y → Labelled m r}
    (a : ∀ u, (p u).proj ∈ C.vicinity) (b : ∀ u, (q u).proj ∈ D.vicinity)
    (f : ∀ u, Arrow hm (standard (a u)) (standard (b u)))
    (hp : Continuous p) (hq : Continuous q) (hf : ∀ i, Continuous fun u => (f u).scale i) :
    ∃! t : Y → Twisted m r, IsLocallyConstant t ∧
      ∀ u, t u • q u = p u ∧ Match hm a b f u (turns m r (t u)) := by
  obtain ⟨g,⟨hg,h⟩,uniq⟩ := family_match hm a b f (Labelled.isCoveringMap.continuous.comp hp)
    (Labelled.isCoveringMap.continuous.comp hq) hf
  obtain ⟨t,⟨ht,e⟩,one⟩ := lift_family hq hp hg (fun u => (h u).1)
  refine ⟨t,⟨ht,fun u => ⟨(e u).2,(e u).1.symm ▸ h u⟩⟩,?_⟩
  rintro s ⟨hs,w⟩
  have k := uniq (fun u => turns m r (s u)) ⟨hs.comp (turns m r),fun u => (w u).2⟩
  exact one _ ⟨hs,fun u => ⟨congrFun k u,(w u).1⟩⟩

theorem Family.labelled_near (F : Family m r Y) (y : Y) (p : Labelled m r)
    (e : (F.atPoint y).base = forget p.proj) :
    ∃ (U : Set Y) (C : Tree m) (hy : y ∈ U) (L : F.Lift hm C U),
      IsOpen U ∧ ∃ (V : Set U) (a : U → Labelled m r), IsOpen V ∧ (⟨y,hy⟩ : U) ∈ V ∧
        ContinuousOn a V ∧ a ⟨y,hy⟩ = p ∧ ∀ v ∈ V, (a v).proj = L.point v := by
  obtain ⟨U,o,hy,L,eq⟩ := F.lift_at hm y e
  obtain ⟨V,ov,hv,s,cs,es,d⟩ := lift_section L.point.continuous _ p eq.symm
  exact ⟨U,_,hy,L,o,V,s,ov,hv,cs,es,d⟩

def family {C : Tree m} {x : Y → Stable m r} (h : Continuous x)
    (a : ∀ u, x u ∈ C.vicinity) : Family m r Y where
  atPoint u := standard (a u)
  tree := C
  fixed _ := rfl
  base := quotient.continuous.comp h
  coeff _ := continuous_const
  sections k := continuous_iff_continuousAt.mpr fun u =>
    (local_continuous (a u) k).comp (f:=x) h.continuousAt

end RootCurve

end LeanK6.Divisibility.Moduli
end
