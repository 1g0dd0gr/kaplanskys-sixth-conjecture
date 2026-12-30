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

public import LeanK6.LinkInvariants.ElementaryTangles.Script
public import LeanK6.LinkInvariants.ClosedBraids.Frame
public import LeanK6.LinkInvariants.ProjectionChange.Planar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tokens
open Braiding Layering LeanK6.Statements.Links CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type} {a b c d x y z : Row C}


open LinkPosition Spatial Slabs LinkApprox Framing SpatialBraid LinkLimit

variable {B : Type*} {n : ℕ} [NeZero n] {v : B → Fin n → E3}
    {K : C1Link B E3} {col : B → C} {p : List C}

def straight (B : Type*) (n : ℕ) : B → Fin n → E3 := fun _ _ => vertical

theorem vertical_turns (r : xyRegular v) (hn : 3 ≤ n) :
    countTurns v (straight B n) = 0 := by
  funext c
  have h := (r.projected hn c).direction
  have e := (frame_homotopy h).correction_eq h
  have g := h.correction_twistedBoard 0
  rw [twistedBoard_zero] at g
  have k : roundedField (straight B n c) = (fun _ => vertical) := by
    funext t
    simp [roundedField,stagger,repeatVertices,straight]
  rw [countTurns,k]
  exact e.trans g

variable [Finite B] {es : List (LinkPosition.Event (Vertex B n))} {u : Script p p}

theorem read_as_closure (r : xyRegular v) (hn : 3 ≤ n)
    (h : Trace (cycle B n) (xCoord v) (yCoord v) (zCoord v) es)
    (w : es.filterMap (record (cycle B n) (yCoord v) (along n col)) = closureWord u) :
    read (v,straight B n) r hn col = Closure.close u.draw := by
  have t := corrected_realizes r (cycle_noShort B hn) (zCoord v) (along_cycle n col) 0 h
  have m := picture_sequence (.twisted t)
  rw [w] at m
  unfold Slabs.read raw
  simp only [vertical_turns r hn,offsets,marked_zero]
  exact as_closure m

variable {m : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g}

theorem to_blackboard (s : Smooth b) :
    Family (fun _ : unitInterval => circuit b)
      (fun i c => linearPath (fun _ => vertical) (blackboard ∘ deriv (circuit b c)) i) := by
  let L := euclidean s
  exact Family.of_deriv (fun _ => L.periodic) (fun i c => periodic_linearPath (fun _ => rfl) ((regular_circuit s c).periodic.comp _) i)
    (fun _ => L.embedded) (fun c => (L.smooth c).continuous.comp continuous_snd)
    (fun c => continuous_linearPath continuous_const
      (continuous_blackboard.comp (regular_circuit s c).continuous))
    (fun _ c => (L.smooth c).differentiable one_ne_zero)
    (fun c => (L.smooth c).continuous_deriv_one.comp continuous_snd)
    (fun i c t => blend_transverse ((regular_circuit s c).nonvertical t) _)

theorem closure_to_sphere {S : Stereo} (h : S.Positive)
    (a : Calculates (circuit (scan (code u))) (fun _ _ => vertical) (paint u) (Closure.close u.draw)) :
    Closure.close u.draw = StereoChange.canonical (SphericalLinks.classOf (framing S u) (paint u)) := by
  have w := (to_blackboard (smooth_scan (code u))).equivalent 0 1 (paint u) (Closure.close u.draw)
  simp only [linearPath_zero,linearPath_one] at w
  apply StereoChange.Computes.eq
  refine ⟨S,avoids S (smooth_scan (code u)),h,?_⟩
  unfold StereoChange.InChart framing geometric
  rw [show ((sphere S (smooth_scan (code u))).project S _).curve =
    circuit (scan (code u)) from funext (projected_curve S (smooth_scan _)),
    show ((sphereBoard S (smooth_scan (code u))).project S _).vector =
      (fun c => blackboard ∘ deriv (circuit (scan (code u)) c)) from
        funext (projected_vector S (smooth_scan _))]
  exact w.mp a

end LeanK6.Divisibility.Tokens
end

