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

public import LeanK6.Moduli.MarkedSpheres.Enlarge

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

namespace Copies

variable {A B : Cover} [TopologicalSpace A.space] [TopologicalSpace B.space]
  [TopologicalSpace B.group] [DiscreteTopology B.group] [ContinuousConstSMul B.group B.space]
  (f : Cover.Map A B) (ab : ∀ g h : B.group, g*h = h*g)

omit [DiscreteTopology B.group] in
theorem enlarge_open (o : IsOpenMap f.map) : IsOpenMap (enlarge f ab).map := by
  change IsOpenMap (fun x : B.group × A.space => x.1 • f.map x.2)
  intro s os
  have e : (fun x : B.group × A.space => x.1 • f.map x.2) '' s =
      ⋃ g : B.group, ((fun z => g • z) ∘ f.map) '' (Prod.mk g ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨⟨g,x⟩,h,rfl⟩
      exact Set.mem_iUnion.mpr ⟨g,x,h,rfl⟩
    intro h
    obtain ⟨g,x,a,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨(g,x),a,rfl⟩
  rw [e]
  exact isOpen_iUnion (fun g => ((isOpenMap_smul g).comp o) _ (os.preimage
    (continuous_const.prodMk continuous_id)))

omit [ContinuousConstSMul B.group B.space] [TopologicalSpace B.space] in
theorem enlarge_inj (i : IsLocallyInjective f.map) :
    IsLocallyInjective (enlarge f ab).map := by
  change IsLocallyInjective (fun x : B.group × A.space => x.1 • f.map x.2)
  rintro ⟨g,x⟩
  obtain ⟨U,o,h,inj⟩ := i x
  refine ⟨_,(isOpen_discrete {g}).prod o,⟨rfl,h⟩,?_⟩
  rintro ⟨a,p⟩ ⟨rfl,hp⟩ ⟨b,q⟩ ⟨rfl,hq⟩ e
  exact Prod.ext rfl (inj hp hq (smul_left_cancel _ e))

theorem presentation (c : Continuous f.map) (o : IsOpenMap f.map)
    (i : IsLocallyInjective f.map) (surj : ∀ b : B.space, ∃ (g : B.group) (x : A.space), g • f.map x = b)
    (lift : ∀ x y (g : B.group), g • f.map y = f.map x →
      ∃! u : A.group, f.hom u = g ∧ u • y = x) : Presentation (enlarge f ab) where
  cont := continuous_prod_of_discrete_left.mpr fun g => (continuous_const_smul g).comp c
  openMap := enlarge_open f ab o
  localInj := enlarge_inj f ab i
  onto b := by
    obtain ⟨g,x,h⟩ := surj b
    exact ⟨(g,x),h⟩
  hom := enlarge_hom f ab lift

end Copies

end LeanK6.Divisibility.Moduli
end
