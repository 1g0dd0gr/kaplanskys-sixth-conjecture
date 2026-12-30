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

public import LeanK6.Moduli.MarkedSpheres.Saturate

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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Presentation
variable {A B D : Cover} [TopologicalSpace A.space] [TopologicalSpace B.space]
    [TopologicalSpace D.space] (f : Cover.Map A B) (hf : Continuous f.map)
    (g : Cover.Map B D) (hg : Continuous g.map)

def atlasMap : Atlas.Map (Action.atlas A) (Action.atlas B) :=
  Action.continuousMap f (continuous_induced_rng.mpr
    (hf.comp (Action.chartHomeo A).continuous))

theorem composition {x y : (Action.atlas A).Orb} (p : x ⟶ y) :
    (atlasMap g hg).induced.map ((atlasMap f hf).induced.map p) =
      (atlasMap (g.comp f) (hg.comp hf)).induced.map p := by
  refine (Action.atlas A).induction (fun {_ _} p =>
    (atlasMap g hg).induced.map ((atlasMap f hf).induced.map p) =
      (atlasMap (g.comp f) (hg.comp hf)).induced.map p) ?_ ?_ ?_ p
  · intro x y p
    rw [Atlas.Map.map_segment,Atlas.Map.map_segment,Atlas.Map.map_segment,
      ← Path.Homotopic.Quotient.map_comp]
    rfl
  · intro x y a
    rw [Atlas.Map.map_jump,Atlas.Map.map_jump,Atlas.Map.map_jump]
    rfl
  intro x y z p q hp hq
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp,hp,hq]

theorem induced_comp :
    (atlasMap f hf).induced ⋙ (atlasMap g hg).induced =
      (atlasMap (g.comp f) (hg.comp hf)).induced :=
  CategoryTheory.Functor.hext (fun _ => rfl)
    (fun _ _ p => heq_of_eq (composition f hf g hg p))

def identity (A : Cover) : Cover.Map A A where
  hom := MonoidHom.id _
  map := id
  equiv _ _ := rfl

theorem induced_id :
    (atlasMap (identity A) continuous_id).induced = 𝟭 (Action.atlas A).Orb := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y p
  apply heq_of_eq
  change (atlasMap (identity A) continuous_id).induced.map p = p
  refine (Action.atlas A).induction (fun {_ _} u =>
    (atlasMap (identity A) continuous_id).induced.map u = u) ?_ ?_ ?_ p
  · intro x y q
    rw [Atlas.Map.map_segment]
    obtain ⟨v⟩ := q
    rfl
  · intro x y a
    rw [Atlas.Map.map_jump]
    rfl
  intro x y z p q hp hq
  rw [CategoryTheory.Functor.map_comp,hp,hq]

theorem functorial {g : Cover.Map A B} {hg : Continuous g.map} (e : f = g) :
    (atlasMap f hf).induced = (atlasMap g hg).induced := by
  subst g
  rfl

end Presentation

end LeanK6.Divisibility.Moduli
end
