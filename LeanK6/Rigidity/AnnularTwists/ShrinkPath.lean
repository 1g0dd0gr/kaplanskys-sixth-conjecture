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

public import LeanK6.Rigidity.AnnularTwists.Edge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open CompactDiffeo

variable {U : Set TwoSphere} {a b Q : ℝ} {G : ℂ → ℂ} {m : ℕ}
    {S : Finset (Fin m)} {r : Fin m → ℝ}

namespace Fixed

variable (f : Fixed U G)

def move (t : I) (x : Conf m) : Conf m :=
  ⟨fun i => shrink G t (x.val i), (f.regular.shrink_bijective t).injective.comp x.property⟩

theorem continuous_move : Continuous (fun u : I × Conf m => f.move u.1 u.2) :=
  (continuous_pi (fun i => f.regular.shrink_continuous.comp
    (continuous_fst.prodMk ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))))).subtype_mk _

theorem move_start (x : Conf m) : f.move 0 x = x :=
  Subtype.ext (funext fun i => congrFun (shrink_start _) (x.val i))

theorem move_end (x : Conf m) (e : ∀ i, G (x.val i) = x.val i) : f.move 1 x = x :=
  Subtype.ext (funext fun i => (congrFun (shrink_finish _) (x.val i)).trans (e i))

def loop (x : Conf m) (e : ∀ i, G (x.val i) = x.val i) : Path x x where
  toFun t := f.move t x
  continuous_toFun := f.continuous_move.comp (continuous_id.prodMk continuous_const)
  source' := f.move_start x
  target' := f.move_end x e

end Fixed

def spin (x : Rotate.Cell (Rotate.regions S 0 a)) (p : Path (1 : Circle) 1) : Path x.val x.val :=
  (p.map (Rotate.atConfig S 0 x).continuous).cast
    (Rotate.rotated_one S 0 x).symm (Rotate.rotated_one S 0 x).symm

theorem Scale.spin_path (hr : Scale S a b Q r) (D : Distortion G Q)
    (f : Fixed U G) (h : Zone U a b) :
    (f.loop (hr.conf D.gt) (hr.fixed f h)).Homotopic
      (spin (x:=hr.atCell D.gt h.le) (D.common f h)) := by
  refine ⟨{
    toFun := fun w => hr.track D h.positive w.1 w.2
    continuous_toFun := hr.track_cont D h.positive f.regular
    map_zero_left := fun t => Subtype.ext (funext (hr.start_edge D h t))
    map_one_left := hr.finish_edge D h f
    prop' := fun s t ht => ?_ }⟩
  rcases ht with h₀ | h₁
  · subst t
    exact (hr.origin_edge D h s).trans (f.move_start _).symm
  · change t = 1 at h₁
    subst t
    exact (hr.terminal_edge D h f s).trans (f.move_end _ (hr.fixed f h)).symm

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
