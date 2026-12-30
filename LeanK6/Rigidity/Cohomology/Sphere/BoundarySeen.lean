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

public import LeanK6.Rigidity.Cohomology.Sphere.Seen
public import LeanK6.Rigidity.Cohomology.Sphere.SLCurve
public import LeanK6.Rigidity.Cohomology.Sphere.Node
public import LeanK6.Rigidity.Cohomology.Sphere.Raw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Atlas ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open PointCollisions Filter
open scoped Topology
variable {α : Type*} (p : List α) (h : 3 ≤ p.length)
variable (y : Special.SL (Fin p.length))
def affineArcMap : C(Ordered p.length, SphereSpace p h) where
  toFun x := (Special.sphereAction (young p.get) (lengthAction p h)).project
    ((byLength p.length h).normalize x, y)
  continuous_toFun := (Special.sphereAction (young p.get) (lengthAction p h)).cont.comp
    ((byLength p.length h).normalize.continuous.prodMk continuous_const)

theorem affineArcMap_loop (a : Path (startPoint p.length) (startPoint p.length)) :
    framedSpherePush p h y (PathClasses.loop (a.map (deck p).cont)) =
      PathClasses.loop (a.map (affineArcMap p h y).continuous) := by
  rw [framedSpherePush_loop p h y a (Path.refl y)]
  congr 1

theorem seen_arc {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (j : C(X,Z)) {o : X} (f : C(Arc.Rim, X)) (a : Path o (f Arc.unit))
    (b : Path Arc.unit Arc.unit) (g : FundamentalGroup X o) (d : ℕ) (hd : d ≠ 0)
    (eq : around a (b.map f.continuous) = g ^ d) {c : Z}
    (lim : Tendsto (j ∘ f) (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c)) :
    LocalSystems.Edge.Seen j o {g} := by
  intro s hs
  obtain rfl : s = g := Set.mem_singleton_iff.mp hs
  refine ⟨c, fun O ho hc => ?_⟩
  obtain ⟨U, hu, hU⟩ := Filter.mem_comap.mp (lim (ho.mem_nhds hc))
  obtain ⟨δ, hd', hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨v, stem, u, eu, su⟩ := small_loop b hd'
  refine ⟨d, hd, f v, a.trans (stem.map f.continuous), u.map f.continuous,
    fun t => hU (hδ (by simpa [Metric.mem_closedBall] using su t)), ?_⟩
  change around (a.trans (stem.map f.continuous)) (u.map f.continuous) = _
  rw [← around_map, eu, push_loop, back_loop]
  exact eq

def nodeArc (x : LocalSystems.Tests p) (m : ℕ) : C(Arc.Rim, SphereSpace p h) :=
  (affineArcMap p h y).comp ⟨curve p x m, curve_cont p x m⟩

theorem nodeArc_value (x : LocalSystems.Tests p) (m : ℕ) :
    around (((approach p x).cast rfl (curve_base p x m)).map (affineArcMap p h y).continuous)
        (Arc.boundary.map (nodeArc p h y x m).continuous) =
      framedSpherePush p h y (nodeLift p x) ^ m := by
  let a := (approach p x).cast rfl (curve_base p x m)
  let b := Arc.boundary.map (curve_cont p x m)
  have e : PathClasses.loop ((((a.trans b).trans a.symm).map (deck p).cont)) =
      nodeLift p x ^ m := by
    have eq := collision_value p x (fun _ => m)
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact eq
  rw [← map_pow, ← e, affineArcMap_loop]
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

def markingArc (i : Fin p.length) (m : ℕ) : C(Arc.Rim, SphereSpace p h) :=
  (affineArcMap p h y).comp (markingOrdered p i m)

theorem markingArc_value (i : Fin p.length) (m : ℕ) :
    around (((Path.refl (startPoint p.length)).cast rfl (markingOrdered_base p i m)).map
        (affineArcMap p h y).continuous)
      (unitCircle.map (markingArc p h y i m).continuous) =
        framedSpherePush p h y (mark p i) ^ m := by
  let a := (Path.refl (startPoint p.length)).cast rfl (markingOrdered_base p i m)
  let b := unitCircle.map (markingOrdered p i m).continuous
  have e : PathClasses.loop ((((a.trans b).trans a.symm).map (deck p).cont)) =
      mark p i ^ m := by
    have eq := marking_value p (fun _ => m) i
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact eq
  rw [← map_pow, ← e, affineArcMap_loop, Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

variable {Z : Type*} [TopologicalSpace Z]
theorem seen_tested (j : C(SphereSpace p h, Z))
    (d : LocalSystems.Tests p → ℕ) (e : Fin p.length → ℕ)
    (hd : ∀ x, d x ≠ 0) (he : ∀ i, e i ≠ 0)
    (hn : ∀ x, ∃ c : Z, Tendsto (j ∘ nodeArc p h y x (d x))
      (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c))
    (hm : ∀ i, ∃ c : Z, Tendsto (j ∘ markingArc p h y i (e i))
      (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c)) :
    LocalSystems.Edge.Seen j (sphereBase p h y)
      (Group.conjugatesOfSet (framedSpherePush p h y '' tested p)) := by
  apply LocalSystems.Edge.Seen.conjugates
  rintro _ ⟨_, hx, rfl⟩
  rcases hx with (⟨x, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨c, hc⟩ := hn x
    exact seen_arc j (nodeArc p h y x (d x)) _ Arc.boundary _ (d x) (hd x)
      (nodeArc_value p h y x (d x)) hc _ (Set.mem_singleton _)
  · obtain ⟨c, hc⟩ := hm i
    exact seen_arc j (markingArc p h y i (e i)) _ unitCircle _ (e i) (he i)
      (markingArc_value p h y i (e i)) hc _ (Set.mem_singleton _)


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
