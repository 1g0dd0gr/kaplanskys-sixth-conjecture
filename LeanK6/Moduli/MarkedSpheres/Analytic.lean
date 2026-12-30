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

public import LeanK6.Moduli.MarkedSpheres.Criterion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Line
open scoped ContDiff
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {C : Tree m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E}
variable {x : E → Stable m r}

theorem Regular.rotate {D : Tree m} (h : Regular C x u) (g : Gauge m r)
    (d : Moduli.rotate g (x u) ∈ D.vicinity) :
    Regular D (fun z => Moduli.rotate g (x z)) u := by
  have a : ContinuousAt (fun z => Moduli.rotate g (x z)) u :=
    (continuous_const_smul g).continuousAt.comp h.continuous
  apply (regular_iff (u:=u) (x:=fun z => Moduli.rotate g (x z)) d a).mpr
  exact fun i k j => (h.slopes i k j).scale ((g.val i k).val / (g.val i j).val)

namespace Chart
variable {x : Stable m r} (c : Chart C x) (hm : 2 ≤ m)

def realization (p : C.Data) : Stable m r :=
  if a : p ∈ c.domain then ((c.param hm).symm ⟨p,a⟩).val else x

theorem realization_apply {p : C.Data} (a : p ∈ c.domain) :
    c.realization hm p = ((c.param hm).symm ⟨p,a⟩).val := dite_eq_left a

theorem coordinates_continuous {y : Stable m r} (h : y ∈ C.vicinity) :
    ContinuousAt C.coordinates y := by
  refine ((Tree.recover_continuous (Tree.mem_locus.mpr h)).comp
    (f:=forget) quotient.continuous.continuousAt).fst.prodMk (continuousAt_pi.mpr ?_)
  exact fun V => (Tree.axis V).continuous h

def analyticChart : OpenPartialHomeomorph (Stable m r) C.Data where
  toFun := C.coordinates
  invFun := c.realization hm
  source := c.U
  target := c.domain
  map_source' y hy := (c.param hm ⟨y,hy⟩).property
  map_target' p hp := by rw [c.realization_apply hm hp];exact ((c.param hm).symm ⟨p,hp⟩).property
  left_inv' y hy := by
    rw [c.realization_apply hm (show C.coordinates y ∈ c.domain from (c.param hm ⟨y,hy⟩).property)]
    exact congrArg Subtype.val ((c.param hm).symm_apply_apply ⟨y,hy⟩)
  right_inv' p hp := by
    rw [c.realization_apply hm hp]
    exact congrArg Subtype.val ((c.param hm).apply_symm_apply ⟨p,hp⟩)
  open_source := c.open_U
  open_target := c.domain_open
  continuousOn_toFun _ h := (coordinates_continuous (c.small (c.sub h))).continuousWithinAt
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : c.domain.domRestrict (c.realization hm) =
        fun v : c.domain => ((c.param hm).symm v).val :=
      funext fun v => c.realization_apply hm v.property
    rw [e]
    exact continuous_subtypeVal.comp (c.param hm).symm.continuous

theorem regular_realization {p : C.Data} (hp : p ∈ c.domain) : Regular C (c.realization hm) p := by
  have v := (c.analyticChart hm).map_target hp
  refine ⟨c.small (c.sub v),(c.analyticChart hm).continuousAt_symm hp,?_⟩
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [c.domain_open.mem_nhds hp] with t ht
  exact (c.analyticChart hm).right_inv ht

theorem transition {D : Tree m} (g : Gauge m r) {p : C.Data} (hp : p ∈ c.domain)
    (q : rotate g (c.realization hm p) ∈ D.vicinity) :
    ContDiffAt ℂ ω (fun z => D.coordinates (rotate g (c.realization hm z))) p :=
  ((c.regular_realization hm hp).rotate g q).coordinates

end Chart

end LeanK6.Divisibility.Moduli
end
