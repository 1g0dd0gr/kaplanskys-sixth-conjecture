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

public import LeanK6.LinkInvariants.SphericalLinks.Equivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SphericalLinks
open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid StereoChange
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {A C : Type} [Finite C] {L : SphereLink C} {F : SphereFraming L} {color : C → A}
    {S : Stereo} {p : List A} {u : Script p p} {D E : FramedLink A} {X : Class A}

open Geometry Strands Framing

def allFrames (L : SphereLink C) (color : C → A) : Set (Class A) :=
  {Y | ∃ G : SphereFraming L, classOf G color = Y}

theorem in_allFrames (F : SphereFraming L) (color : C → A) :
    classOf F color ∈ allFrames L color := ⟨F,rfl⟩

omit [Finite C] in
theorem sphere_ext {M : SphereLink C} (u : ∀ i, L.curve i = M.curve i) : L = M := by
  rcases L with ⟨⟨l,_,_,_,_⟩,_⟩
  rcases M with ⟨⟨m,_,_,_,_⟩,_⟩
  have e : l = m := funext u
  subst m
  rfl

omit [Finite C] in
theorem curve_ext {l m : C1Link C E3} (u : ∀ i, l.curve i = m.curve i) : l = m := by
  rcases l with ⟨l,_,_,_,_⟩
  rcases m with ⟨m,_,_,_,_⟩
  have e : l = m := funext u
  subst m
  rfl

theorem projected_frames (h : L.Avoids S) (color : C → A) :
    kind S (L.project S h) color = allFrames L color := by
  have e : liftLink S (L.project S h) = L :=
    sphere_ext fun c => funext (L.back_project S h c)
  ext X
  constructor
  · rintro ⟨G,rfl⟩
    rw [← congrArg (fun M => allFrames M color) e]
    exact in_allFrames _ _
  rintro ⟨G,rfl⟩
  exact ⟨_,return_class G h color⟩

variable {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {δ ε : ℝ} {h : L.Avoids S}

theorem representative_frames [TopologicalSpace C]
    (q : Representative F S h δ v w ε) (color : C → A) :
    models S (net v color) = allFrames L color := by
  have a : Vary q.path.core := by
    constructor
    · intro i
      exact continuous_linearPath ((L.project S h).smooth i).continuous (curve_smooth _ q.path.width).continuous
    intro i
    let d (u : unitInterval) := deriv ((q.path.core u).curve i)
    have e : d = linearPath (deriv ((L.project S h).curve i)) (deriv (curve (v i) ε)) :=
      funext (deriv_linearPath ((L.project S h).smooth i) (curve_smooth _ q.path.width))
    change Continuous (Function.uncurry d)
    rw [e]
    exact (q.path.straight i).continuous_direction
  have z : q.path.core 0 = L.project S h := curve_ext q.path.core_zero
  have y : q.path.core 1 = q.toFramedRounding.toRounding.link := curve_ext q.path.core_one
  rw [net_rounded q.toFramedRounding,← y,← projected_frames h,← z]
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  exact a.kind_eq S color 1 0

end LeanK6.Divisibility.SphericalLinks
end

