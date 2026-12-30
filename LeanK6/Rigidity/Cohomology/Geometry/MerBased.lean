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

public import LeanK6.Rigidity.Cohomology.Geometry.MerTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Access paths in the colored quotient. Lifting determines the endpoint labeling even
when the conjugating braid permutes the colors.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
namespace PointCollisions
variable {l t : ℕ}
open Sheet

open Atlas
open scoped unitInterval

theorem same_transport {x y z w : Points m}
    (a : Path x y) (b : Path z w) (h : ∀ u, a u = b u) :
    (atlas m).T a = (atlas m).T b := by
  have hx := a.source.symm.trans ((h 0).trans b.source)
  have hy := a.target.symm.trans ((h 1).trans b.target)
  subst z w
  rw [show a=b from Path.ext (funext h)]

theorem access (x : Conf m) (g : Disk m) :
    ∃ p : Path (q (origin m)) (q x), (atlas m).T p = g⁻¹ := by
  let v : Path (q (origin m)) (q x) :=
    (PathConnectedSpace.joined (origin m) x).somePath.map (full m).cont
  obtain ⟨u,hu⟩ := PathClasses.onto ((identification m).e.symm ((atlas m).T v * g))
  have e : ((atlas m).T u)⁻¹ = (atlas m).T v * g :=
    (congrArg (identification m).e hu).trans ((identification m).e.apply_symm_apply _)
  refine ⟨u.trans v,?_⟩
  rw [Charts.read_trans,inv_eq_iff_eq_inv.mp e]
  group

theorem lift_to (x : Conf m) (g : Disk m) :
    ∃ (f : Perm m) (p : Path (origin m) (permute f x)),
      (atlas m).T (p.map (full m).cont) = g⁻¹ := by
  obtain ⟨u,hu⟩ := access x g
  obtain ⟨v,hv,h0⟩ := (full m).covering.exists_path_lifts u.toContinuousMap (origin m) u.source
  have eq : q x = q (v 1) := (congrFun hv 1 |>.trans u.target).symm
  obtain ⟨f,hf⟩ := ((full m).orbit x _).mp eq
  let p : Path (origin m) (permute f x) := ⟨v,h0,hf.symm⟩
  exact ⟨f,p,(same_transport _ u (fun t => congrFun hv t)).trans hu⟩

variable {α : Type*} (w : List α)
abbrev cproj : Conf w.length → Configuration w := project (young w.get)
abbrev ccont : Continuous (cproj w) := (action (young w.get)).cont

def around {Y : Type*} [TopologicalSpace Y] {x y : Y}
    (a : Path x y) (p : Path y y) : FundamentalGroup Y x :=
  PathClasses.loop ((a.trans p).trans a.symm)

theorem around_read {u : Configuration w} (a : Path (base w) u) (p : Path u u) :
    (artin w (around a p)).val =
      let D := atlas w.length
      let f := forget_cont (young w.get)
      D.T (a.map f) * (D.T (p.map f))⁻¹ * (D.T (a.map f))⁻¹ := by
  let f := forget_cont (young w.get)
  change read w.length (PathClasses.loop (((a.trans p).trans a.symm).map f)) = _
  rw [Sheet.read,Charts.holonomy_loop,Path.map_trans,Path.map_trans,← Path.map_symm,
      Charts.read_trans,Charts.read_trans,Charts.read_symm]
  dsimp only
  group

theorem prescribe {x : Conf w.length} (b : Path x x) (g : Disk w.length) :
    ∃ (f : Perm w.length) (a : Path (base w) (cproj w (permute f x))),
      (artin w (around a ((b.map (permute f).continuous).map (ccont w)))).val =
        g⁻¹ * ((atlas w.length).T (b.map (full w.length).cont))⁻¹ * g := by
  obtain ⟨f,p,hp⟩ := lift_to x g
  refine ⟨f,p.map (ccont w),?_⟩
  have eq := same_transport
    (((b.map (permute f).continuous).map (ccont w)).map (forget_cont (young w.get)))
    (b.map (full w.length).cont) (fun u => q_permute f (b u))
  rw [around_read]
  dsimp only
  change (atlas w.length).T ((p.map (ccont w)).map (forget_cont (young w.get))) = g⁻¹ at hp
  rw [eq,hp,inv_inv]

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
