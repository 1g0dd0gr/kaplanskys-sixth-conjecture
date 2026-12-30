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

public import LeanK6.LinkInvariants.SphericalLinks.Empty

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.SphericalLinks

open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid
open Set Filter Topology

open Function
open LeanK6.Divisibility.Framing

variable {A C B : Type}

structure RibbonMotion {L M : SphereLink C} (F : SphereFraming L) (G : SphereFraming M) where
  ambient : AmbientIsotopy S3
  core : unitInterval → SphereLink C
  field : ∀ s, SphereFraming (core s)
  start : ∀ i t, (core 0).curve i t = L.curve i t
  finish : ∀ i t, (core 1).curve i t = M.curve i t
  first : ∀ i t, (field 0).vector i t = F.vector i t
  last : ∀ i t, (field 1).vector i t = G.vector i t
  track : ∀ s i t, (ambient.flow s (⟨L.curve i t,mem_sphere_zero_iff_norm.mpr (L.unit i t)⟩ :
    S3) : E4) = (core s).curve i t
  regular : ∀ i, Continuous (fun p : unitInterval × ℝ => smoothPair (field p.1) i p.2)

section

variable {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {ε δ : ℝ}

theorem path_regular {A : AmbientIsotopy S3} (p : RibbonPath F S h v w ε δ A) (i : C) :
    Continuous (fun a : unitInterval × ℝ => smoothPair (p.framing a.1) i a.2) := by
  let x (u : unitInterval) := (p.core u).curve i
  let d (u : unitInterval) := deriv (x u)
  let W (u : unitInterval) := (p.field u).vector i
  have hx : Continuous (uncurry x) :=
    continuous_linearPath ((L.project S h).smooth i).continuous (curve_smooth _ p.width).continuous
  have hd : Continuous (uncurry d) := by
    have e : d = linearPath (deriv ((L.project S h).curve i)) (deriv (curve (v i) ε)) :=
      funext (deriv_linearPath ((L.project S h).smooth i) (curve_smooth _ p.width))
    rw [e]
    exact (p.straight i).continuous_direction
  have hv : Continuous (uncurry W) := (p.straight i).continuous_field
  have hp : Continuous S.pull :=
    ((S.smooth_back (m := 1 + 1)).fderiv_right (m := 1) le_rfl).continuous
  have e : (fun a : unitInterval × ℝ => smoothPair (p.framing a.1) i a.2) =
      fun a => liftPair S (x a.1) (d a.1) (W a.1) a.2 :=
    funext fun a => congrFun (lift_pair S (p.field a.1) i) _
  rw [e]
  exact ((S.smooth_back (m := 1)).continuous.comp hx).prodMk
    (((hp.comp hx).clm_apply hd).prodMk ((hp.comp hx).clm_apply hv))

def motion [TopologicalSpace C] (q : Representative F S h δ v w ε) :
    RibbonMotion F q.frame where
  ambient := q.isotopy
  core := q.path.spherical
  field := q.path.framing
  start := q.path.curve_start
  finish := fun _ _ => rfl
  first := q.path.vector_start
  last := fun _ _ => rfl
  track := q.path.track_core
  regular := path_regular q.path

end

structure Reparametrization {L : SphereLink C} {M : SphereLink B}
    (F : SphereFraming L) (G : SphereFraming M) (a : C → A) (b : B → A) where
  components : C ≃ B
  colors : ∀ i, b (components i) = a i
  angle : C → ℝ ≃o ℝ
  degree : ∀ i t, angle i (t + 1) = angle i t + 1
  smooth : ∀ i, ContDiff ℝ 1 (angle i)
  positive : ∀ i t, 0 < deriv (angle i) t
  traces : ∀ i t, M.curve (components i) (angle i t) = L.curve i t
  vectors : ∀ i t, G.vector (components i) (angle i t) = F.vector i t

end LeanK6.Divisibility.SphericalLinks
end

