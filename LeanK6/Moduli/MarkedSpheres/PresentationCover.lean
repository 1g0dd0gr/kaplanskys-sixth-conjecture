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

public import LeanK6.Moduli.MarkedSpheres.Presentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Presentation

variable {A B : Cover} [TopologicalSpace A.space] [TopologicalSpace B.space]
  [ContinuousConstSMul A.group A.space]
  {f : Cover.Map A B} (h : Presentation f)

theorem arrow_constant {Y : Type*} [TopologicalSpace Y] {p q : Y → A.space}
    (hp : Continuous p) (hq : Continuous q)
    (u : Y → A.group) (c : IsLocallyConstant (f.hom ∘ u))
    (e : ∀ y, u y • p y = q y) (h : Presentation f) : IsLocallyConstant u := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  obtain ⟨U,o,a,inj⟩ := h.localInj (q y)
  have w : Continuous (fun z => u y • p z) := (continuous_const_smul _).comp hp
  have v : u y • p y ∈ U := (e y).symm ▸ a
  filter_upwards [c.eventually_eq y,hq.continuousAt.preimage_mem_nhds (o.mem_nhds a),
    w.continuousAt.preimage_mem_nhds (o.mem_nhds v)] with z k r s
  refine h.unique (x:=p z) k ((e z).trans (inj r s ?_))
  rw [← e z,f.equiv,f.equiv,show f.hom (u z) = f.hom (u y) from k]

def refinement : Orbifold.Atlas.Refinement (Action.atlas A) (Action.atlas B) where
  proj := Action.continuousMap f (continuous_induced_rng.mpr
    (h.cont.comp (Action.chartHomeo A).continuous))
  onto := by
    rintro ⟨b⟩
    obtain ⟨x,rfl⟩ := h.onto b
    exact ⟨⟨x⟩,rfl⟩
  covering := (h.covering.comp_homeomorph (Action.chartHomeo A)).homeomorph_comp
    (Action.chartHomeo B).symm
  full := h.maps_fully
  faithful := h.maps_faithfully
  continuous_family := by
    intro g hs ht hg
    refine (Action.continuous_arrows A g).mpr ⟨hs,ht,?_⟩
    exact arrow_constant ((Action.chartHomeo A).continuous.comp ht)
      ((Action.chartHomeo A).continuous.comp hs) (fun z => (g z).hom.val)
      ((Action.continuous_arrows B _).mp hg).2.2 (fun z => (g z).hom.property) h

end Presentation

end LeanK6.Divisibility.Moduli
end
