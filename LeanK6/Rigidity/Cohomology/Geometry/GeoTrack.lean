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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The endpoint permutation as a homomorphism on the fundamental group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open LeanK6.PeriodMaps.Atlas.PathClasses
attribute [local instance] Path.Homotopic.setoid
namespace Deck
variable {Y X G : Type*} [TopologicalSpace Y] [TopologicalSpace X] [Group G]
  {q : Y → X} (A : Deck q G)

variable [Finite G] [T2Space Y] (x : Y)

def endpoint (p : Path (q x) (q x)) : G :=
  (A.exists_ends x p).choose

theorem ends_endpoint (p : Path (q x) (q x)) : A.Ends x p (A.endpoint x p) :=
  (A.exists_ends x p).choose_spec

theorem endpoint_eq (p : Path (q x) (q x)) (g : G) (h : A.Ends x p g) :
    A.endpoint x p = g :=
  Ends.unique A (A.ends_endpoint x p) h (Path.Homotopic.refl p)

def descend : Path.Homotopic.Quotient (q x) (q x) → G :=
  Quotient.lift (A.endpoint x) (fun p r h =>
    Ends.unique A (A.ends_endpoint x p) (A.ends_endpoint x r) h)

def track : FundamentalGroup X (q x) →* G where
  toFun a := A.descend x (unpack a)
  map_one' := A.endpoint_eq x _ _ (Ends.one A x)
  map_mul' g h := by
    obtain ⟨p,rfl⟩ := Atlas.PathClasses.onto g
    obtain ⟨r,rfl⟩ := Atlas.PathClasses.onto h
    exact A.endpoint_eq x _ _ (Ends.mul A (A.ends_endpoint x p) (A.ends_endpoint x r))

theorem track_loop (p : Path (q x) (q x)) : A.track x (loop p) = A.endpoint x p := rfl

theorem project_path (g : G) (u : Path x (A.move g x)) :
    A.track x (loop ((u.map A.cont).cast rfl (A.move_eq g x).symm)) = g :=
  A.endpoint_eq x _ _ ⟨u,fun _ => rfl⟩

theorem track_onto [PathConnectedSpace Y] : Function.Surjective (A.track x) := by
  intro g
  obtain ⟨u⟩ := PathConnectedSpace.joined x (A.move g x)
  exact ⟨_,A.project_path x g u⟩

theorem track_iff (p : Path (q x) (q x)) (g : G) :
    A.track x (loop p) = g ↔ A.Ends x p g :=
  ⟨fun h => h ▸ (show A.Ends x p (A.track x (loop p)) from A.ends_endpoint x p),
    A.endpoint_eq x p g⟩

/-- Exactness at the base fundamental group. -/
theorem track_kernel :
    (A.track x).ker = (push A.cont x).range := by
  ext a
  constructor
  · intro ha
    obtain ⟨p,rfl⟩ := Atlas.PathClasses.onto a
    obtain ⟨u,hu⟩ := (A.track_iff x p 1).mp (MonoidHom.mem_ker.mp ha)
    let v : Path x x := u.cast rfl (A.one x).symm
    refine ⟨loop v,?_⟩
    rw [push_loop,show v.map A.cont = p from Path.ext (funext hu)]
  · rintro ⟨b,rfl⟩
    obtain ⟨p,rfl⟩ := Atlas.PathClasses.onto b
    rw [MonoidHom.mem_ker,push_loop,A.track_iff]
    exact ⟨p.cast rfl (A.one x),fun _ => rfl⟩

end Deck
end LeanK6.PeriodMaps.Sphere.Geo
