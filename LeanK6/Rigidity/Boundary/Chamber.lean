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

public import LeanK6.Rigidity.Boundary.Rim

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Topology Filter Pentagon Harmonic
open scoped unitInterval

variable {r : ℕ} [NeZero r] {h : Theory} {M : TwistedSpheres h r}

/-- Data used by the endpoint-difference calculation for an abstract
sphere theory. The concrete maps of `RealLift.filled` are continuous.
The abstract cover types need not carry a topology. -/
structure ChamberLift (K : RealChambers M) where
  seg : I → M.X 3
  seg_eq : seg = K.chamber
  map : Point → M.X 4
  boundary : ∀ i t, map ((road i).2.2 t) = K.pentagon ((road i).2.2 t)

theorem ChamberLift.corner {K : RealChambers M} (L : ChamberLift K) :
    L.map x₀ = K.pentagon x₀ := by
  rw [← ab.source]
  exact L.boundary 1 0

/-- For a sphere theory specified only as a group action on sets, the
comparison on the rim suffices without a specified continuous filling. -/
def ChamberLift.standard (K : RealChambers M) : ChamberLift K :=
  ⟨K.chamber,rfl,K.pentagon,fun _ _ => rfl⟩

namespace RealLift

def segment (r : ℕ) [NeZero r] : C(I, Labelled 3 r) :=
  ⟨fun t => lifted (Spheres.edge r t), chamber_continuous⟩

def polygon (r : ℕ) [NeZero r] : C(Point, Labelled 4 r) :=
  ⟨fill r, fill_continuous⟩

theorem polygon_interior (p : Point) (hu : 0 < u p) (hv : u p < v p) (hw : v p < 1) :
    ∃ x : {x : Fin 4 → ℝ // StrictMono x},
      x.val = ![0,1-v p,b p,1] ∧ polygon r p = lifted (realRoots r x).toStable := by
  obtain ⟨x,hx,e⟩ := interior (r:=r) p hu hv hw
  exact ⟨x,hx,fill_eq p _ (realRoots_positive x).chamber e⟩

/-- Approach an edge point, including either endpoint, along any filter.
The limiting label is the one prescribed by clutching. -/
theorem polygon_limit {α : Type*} {f : Filter α} {q : α → Point} (i : Fin 5) (t : I)
    (hq : Tendsto q f (𝓝 ((road i).2.2 t))) :
    Tendsto (polygon r ∘ q) f (𝓝 ((chambers r).pentagon ((road i).2.2 t))) := by
  rw [← fill_road]
  exact ((polygon r).continuous.tendsto _).comp hq

/-- The two paths are homotopic on the labelled cover itself. -/
theorem lifted_two_roads :
    Path.Homotopic (((de.trans bc).trans ea).map (polygon r).continuous)
      ((ab.trans cd).map (polygon r).continuous) :=
  two_roads.map (polygon r)

end RealLift
end LeanK6.Divisibility.BoundaryRigidity
end
