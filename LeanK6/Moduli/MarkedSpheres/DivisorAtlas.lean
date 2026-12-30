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

public import LeanK6.Moduli.MarkedSpheres.Partitions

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
open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.PeriodMaps.Canonical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Cut

variable (S : Cut m) [NeZero r]

def divisor : Set (Curves m) := {q | S.val ∈ q.clusters}

abbrev Stratum (S : Cut m) (r : ℕ) [NeZero r] := {x : Stable m r // forget x ∈ S.divisor}

def rotateBy (g : Gauge m r) (x : S.Stratum r) : S.Stratum r :=
  ⟨rotate g x.val,by rw [← (orbit_iff (x:=x.val) (y:=rotate g x.val)).mp ⟨g,rfl⟩]; exact x.property⟩

instance stratumAction : MulAction (Gauge m r) (S.Stratum r) where
  smul := S.rotateBy
  one_smul _ := Subtype.ext (rotate_one _)
  mul_smul _ _ _ := Subtype.ext (rotate_mul _ _ _)

def atlasCover (r : ℕ) [NeZero r] : Cover := ⟨Gauge m r,S.Stratum r⟩

instance atlasTop : TopologicalSpace (S.atlasCover r).space :=
  inferInstanceAs (TopologicalSpace (S.Stratum r))

def includeCut (r : ℕ) [NeZero r] : Cover.Map (S.atlasCover r) (rooted m r) where
  hom := MonoidHom.id _
  map x := x.val
  equiv _ _ := rfl

abbrev atlas (r : ℕ) [NeZero r] := Action.atlas (S.atlasCover r)

def ambient (r : ℕ) [NeZero r] : Atlas.Map (S.atlas r) (rootAtlas m r) :=
  Presentation.atlasMap (S.includeCut r) continuous_subtypeVal

theorem local_equation {C : Tree m} {x : Stable m r} (hx : x ∈ C.vicinity) :
    forget x ∈ S.divisor ↔ S.sectionRoot C x = 0 :=
  (S.zero hx).symm

end Cut

namespace Partitions
open Grafted
variable {n : ℕ} (e : m+1 = n) (d : Partition n)

theorem permute_set (q : Curves m) :
    Curves.permute (positions m (position e d).braid) q ∈ (cut e d).divisor ↔
      q ∈ boundary (boundaryJoin e d) := by
  change strands e d ∈ (Curves.permute (positions m (position e d).braid) q).clusters ↔
    seam (boundaryJoin e d) ∈ q.clusters
  simpa only [reindex e d] using Curves.permute_clusters (positions m (position e d).braid)
    q (seam (boundaryJoin e d))

theorem permute_chart [NeZero r] (x : Stable m r) :
    forget ((position e d).braid • x) ∈ (cut e d).divisor ↔ forget x ∈ boundary (boundaryJoin e d) := by
  rw [relabel,permute_set]

def markHomeo (r : ℕ) [NeZero r] :
    Marked (boundaryJoin e d) r ≃ₜ (cut e d).Stratum r :=
  Homeomorph.subtype (Homeomorph.smul (position e d).braid)
    (fun x => (permute_chart e d x).symm)

end Partitions

end LeanK6.Divisibility.Moduli
end
