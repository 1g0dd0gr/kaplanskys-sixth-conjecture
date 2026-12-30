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

public import LeanK6.Moduli.Stacks.GeneralForms.Weak

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms


open MeasureTheory
variable {A : Orbifold.Atlas} {I : Type*}


variable {E L : LocalSystem A.Orb}

structure FlatIso (E L : LocalSystem A.Orb) where
  forward : E.Flat L
  backward : L.Flat E
  left : ∀ x v, backward.app x (forward.app x v) = v
  right : ∀ x v, forward.app x (backward.app x v) = v

namespace FlatIso

def ofPath {B : Type} [Groupoid.{0} B] (S : LocalSystem B) {F G : A.Orb ⥤ B}
    (α : F ⟶ G) : FlatIso (S.pull F) (S.pull G) where
  forward := S.forward α
  backward := S.backward α
  left := S.backward_forward α
  right := S.forward_backward α

theorem cancel (P : FlatIso E L) (c : L.Z) :
    P.forward.pushZ (P.backward.pushZ c) = c :=
  Subtype.ext (funext fun x => funext fun y => funext fun p => P.right x (c.val x y p))

end FlatIso

namespace Neighborhood

variable (C : Neighborhood A) (P : E.Flat L) {b : E.Z}

def frame (p : C.V) : Std (Module.finrank ℂ (E.fiber (C.plot.pt p))) →L[ℝ]
    Std (Module.finrank ℂ (L.fiber (C.plot.pt p))) :=
  ((coords _).toLinearMap.comp ((P.app (C.plot.pt p)).comp
    (coords _).symm.toLinearMap)).toContinuousLinearMap.restrictScalars ℝ

theorem frame_value (p : C.V) (t : E.fiber (C.plot.pt p)) :
    C.frame P p (coords _ t) = coords _ (P.app _ t) := by
  change coords _ (P.app _ ((coords _).symm (coords _ t))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem frame_cancel (T : FlatIso E L) (p : C.V) (u : Std (Module.finrank ℂ
    (E.fiber (C.plot.pt p)))) :
    C.frame T.backward p (C.frame T.forward p u) = u := by
  obtain ⟨t,rfl⟩ := (coords (E.fiber (C.plot.pt p))).surjective u
  rw [frame_value,frame_value,T.left]

theorem primitive_push (b : E.Z) (p : C.V) :
    C.primitive L (P.pushZ b) p = C.frame P p ∘ C.primitive E b p :=
  funext fun _ => (C.frame_value P p _).symm

variable {C}

theorem Smooth.push (h : C.Smooth E b) : C.Smooth L (P.pushZ b) := by
  intro p
  rw [primitive_push]
  exact (C.frame P p).contDiff.comp_contDiffOn (h p)

theorem Smooth.slope_push (h : C.Smooth E b) (t : C.Directions) :
    C.slope L (P.pushZ b) t = C.frame P 0 (C.slope E b t) := by
  have hd := ((h 0).contDiffAt (C.opens.mem_nhds t.1.property)).differentiableAt one_ne_zero
  unfold slope
  rw [primitive_push]
  exact DFunLike.congr_fun ((C.frame P 0).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv t.2

end Neighborhood

theorem Closed.push {C : I → Neighborhood A} {b : E.Z} (h : Closed C b) (P : E.Flat L) :
    Closed C (P.pushZ b) := by
  refine ⟨?_,fun i => (h.smooth i).push P⟩
  intro x y g
  change P.app _ (b.val _ _ (A.jump g)) = 0
  rw [h.normalized,map_zero]


end LeanK6.Divisibility.GeneralForms
end
