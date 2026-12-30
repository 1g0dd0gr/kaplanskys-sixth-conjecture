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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoColors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The ordinary Artin presentation for configuration space induces the
corresponding identification for the colored disk.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open LeanK6.ColoredSpheres.Braid DiskBraids

abbrev Ordinary (m : ℕ) := GroupAt ⊤ (origin m)

structure Identification (m : ℕ) where
  e : Ordinary m ≃* Disk m
  ends : ∀ g, positions m (e g) = (full m).track (origin m) g

variable {α : Type*} (p : List α)

abbrev Configuration := Space (young p.get)
abbrev base : Configuration p := project (young p.get) (origin p.length)
abbrev LoopGroup := FundamentalGroup (Configuration p) (base p)

namespace Identification
variable (A : Identification p.length)

theorem preimage :
    (colored p).comap A.e.toMonoidHom =
      (young p.get).comap ((full p.length).track (origin p.length)) := by
  rw [colors]
  ext g
  change positions p.length (A.e g) ∈ young p.get ↔ _
  rw [A.ends]; rfl

def coloredEquiv : LoopGroup p ≃* colored p :=
  (subgroup (young p.get) (origin p.length)).trans
    ((MulEquiv.subgroupCongr (A.preimage p).symm).trans
      ((A.e.subgroupMap ((colored p).comap A.e.toMonoidHom)).trans
        (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective
          (f:=A.e.toMonoidHom) A.e.surjective (colored p)))))

theorem underlying (g : LoopGroup p) :
    (A.coloredEquiv p g).val = A.e (erase (young p.get) (origin p.length) g) := rfl

theorem colored_endpoint (g : LoopGroup p) :
    positions p.length (A.coloredEquiv p g).val =
      ((action (young p.get)).track (origin p.length) g).val := by
  rw [underlying,A.ends,erase_track]

end Identification
end LeanK6.PeriodMaps.Sphere.Geo
