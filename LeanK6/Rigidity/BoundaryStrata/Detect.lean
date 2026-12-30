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

public import LeanK6.Rigidity.BoundaryStrata.Basepoints
public import LeanK6.Rigidity.BoundaryStrata.Dense
public import LeanK6.Moduli.MarkedSpheres.Trivalent
public import LeanK6.ColoredSpheres.Cabling.Boundary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Normalization
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold Cochain Canonical Harmonic
open Moduli.Partitions Moduli.Grafted
open LeanK6.PeriodMaps.Sphere.Geo
open scoped CategoryTheory.Prod
open scoped Classical

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n) (hm : 2 ≤ m)

include hm in
theorem reachable (p : Labelled m r) :
    ∀ y : (rootAtlas m r).Orb, Nonempty (rootPoint p.proj ⟶ y) := by
  intro y
  obtain ⟨q,hq⟩ := labelled_surj (rootValue y)
  exact ⟨arc hm p q ≫ eqToHom (congrArg rootPoint hq)⟩

theorem projection_zero (E : LocalSystem (rootAtlas m r).Orb) (a : E.H) :
    E.pullH (projection e r).induced a = 0 ↔
      ∀ d : Partition n, E.pullH (inclusion e d r) a = 0 := by
  rw [projection_induced,zero_iff]

include hm in
theorem injective (C : Moduli.Tree m) (dim : 2 ≤ Module.finrank ℂ C.Data)
    (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) :
    Function.Injective (E.pullH (projection e r).induced) := by
  have hn : 5 ≤ n := by
    rw [C.dimension hm] at dim
    omega
  let p := trivalent m r
  let x := rootPoint p.proj
  let ρ := E.monodromy x
  let φ := based hm p
  have onto : Function.Surjective φ := (root_loops hm p).symm.surjective
  obtain ⟨charts⟩ := exists_charts (spheres r) e hn φ onto ρ (ss x)
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  rw [projection_zero] at h
  apply E.loop_injective x (reachable hm p)
  rw [map_zero]
  have w : E.loopH x a ∈ Cochain.localKernel ρ (fun d => faceIncl e d φ) := by
    rw [Cochain.localKernel,Submodule.mem_iInf]
    intro d
    apply LinearMap.mem_ker.mpr
    let q : Sources e d r := (trivalent _ _,trivalent _ _)
    exact restrict_zero e d hm p q E a (h d)
  rw [Detection.boundary_injective hn ρ _ charts,Submodule.mem_bot] at w
  exact w

include hm in
theorem detect (hn : 5 ≤ n) (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple)
    (a : E.H) (h : ∀ d : Partition n, E.pullH (rootFace e d r) a = 0) : a = 0 := by
  let C := reconstruct (trivalent m r).proj
  have dim : 2 ≤ Module.finrank ℂ C.Data := by
    rw [C.dimension hm]
    omega
  apply injective e hm C dim E ss
  rw [map_zero,projection_zero]
  exact fun d => of_product e d hm E a (h d)

end LeanK6.Divisibility.RootForms.Normalization
end
