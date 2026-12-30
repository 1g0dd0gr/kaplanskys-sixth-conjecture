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

public import LeanK6.LinkInvariants.Regularization.Path

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

variable {C : Type*} (S : Stereo) (l : C1Link C E3)

theorem deriv_back (i : C) (t : ℝ) : deriv (S.back ∘ l.curve i) t =
    S.pull (l.curve i t) (deriv (l.curve i) t) :=
  ((S.hasFDerivAt_back _).comp_hasDerivAt t
    ((l.smooth i).differentiable one_ne_zero t).hasDerivAt).deriv

def liftLink : SphereLink C where
  curve i := S.back ∘ l.curve i
  periodic i := (l.periodic i).comp S.back
  smooth i := S.smooth_back.comp (l.smooth i)
  immersed i t := by
    rw [deriv_back]
    intro he
    exact l.immersed i t (S.injective_pull _ (he.trans (map_zero _).symm))
  embedded i j s t he := l.embedded _ _ _ _ (S.injective_back he)
  unit i t := S.unit_back _

theorem lift_avoids : (liftLink S l).Avoids S := fun _ _ => S.back_ne_pole _

theorem lift_project (i : C) :
    ((liftLink S l).project S (lift_avoids S l)).curve i = l.curve i :=
  funext fun _ => S.forward_back _

variable {l} (g : LinkApprox.Framing l)

def liftFrame : SphereFraming (liftLink S l) where
  vector i t := S.pull (l.curve i t) (g.vector i t)
  periodic i := by
    intro t
    simp only [l.periodic i t, g.periodic i t]
  smooth i := by
    have h : ContDiff ℝ 1 S.pull := (S.smooth_back (m := 1 + 1)).fderiv_right le_rfl
    exact (h.comp (l.smooth i)).clm_apply (g.smooth i)
  transverse i t := by
    change LinearIndependent ℝ ![deriv (S.back ∘ l.curve i) t, S.pull (l.curve i t) (g.vector i t)]
    rw [deriv_back]
    exact (valid_liftPair S (l.curve i) (deriv (l.curve i)) (g.vector i) t
      (g.transverse i t)).2.2.2
  tangent _ _ := S.pull_tangent _ _

theorem lift_project_vector (i : C) :
    ((liftFrame S g).project S (lift_avoids S l)).vector i = g.vector i :=
  funext fun _ => S.push_pull _ _

theorem lift_band (i : C) (t a : ℝ) :
    (liftFrame S g).band S (lift_avoids S l) i t a = S.back (ribbon (l.curve i) (g.vector i) t a) := by
  rw [SphereFraming.band, lift_project, lift_project_vector]

theorem lift_pair (i : C) :
    smoothPair (liftFrame S g) i = liftPair S (l.curve i) (deriv (l.curve i)) (g.vector i) := by
  funext t
  change (S.back (l.curve i t), deriv (S.back ∘ l.curve i) t, S.pull (l.curve i t) (g.vector i t)) = _
  rw [deriv_back]
  rfl

namespace RibbonPath

variable {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {ε δ : ℝ} {A : AmbientIsotopy S3}
  (p : RibbonPath F S h v w ε δ A)

def spherical (u : unitInterval) : SphereLink C := liftLink S (p.core u)

def framing (u : unitInterval) : SphereFraming (p.spherical u) := liftFrame S (p.field u)

theorem avoids (u : unitInterval) : (p.spherical u).Avoids S := lift_avoids _ _

theorem track_band (u : unitInterval) (i : C) (t : ℝ) (a : Icc (-δ) δ) :
    (A.flow u (S.toSphere (LinkApprox.ribbon ((L.project S h).curve i) ((F.project S h).vector i) t a)) : E4) =
      (p.framing u).band S (p.avoids u) i t a := by
  rw [p.carries.band]
  exact (lift_band S (p.field u) i t a).symm

theorem curve_start (i : C) (t : ℝ) : (p.spherical 0).curve i t = L.curve i t := by
  change S.back ((p.core 0).curve i t) = _
  rw [p.core_zero, L.back_project]

theorem vector_start (i : C) (t : ℝ) : (p.framing 0).vector i t = F.vector i t := by
  change S.pull ((p.core 0).curve i t) ((p.field 0).vector i t) = _
  rw [p.core_zero, p.field_zero, F.pull_project]

theorem curve_end (i : C) :
    ((p.spherical 1).project S (p.avoids 1)).curve i = curve (v i) ε :=
  (lift_project S (p.core 1) i).trans (p.core_one i)

theorem vector_end (i : C) :
    ((p.framing 1).project S (p.avoids 1)).vector i = curve (w i) ε :=
  (lift_project_vector S (p.field 1) i).trans (p.field_one i)

theorem track_vector (u : unitInterval) (i : C) (t : ℝ) :
    HasDerivAt (fun a : ℝ => (A.flow u (S.toSphere (LinkApprox.ribbon
      ((L.project S h).curve i) ((F.project S h).vector i) t a)) : E4))
        ((p.framing u).vector i t) 0 := by
  apply ((p.framing u).band_derivative S (p.avoids u) i t).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr p.radius) p.radius] with a ha
  exact p.track_band u i t ⟨a,ha⟩

theorem track_core (u : unitInterval) (i : C) (t : ℝ) :
    (A.flow u (⟨L.curve i t, mem_sphere_zero_iff_norm.mpr (L.unit i t)⟩ : S3) : E4) =
      (p.spherical u).curve i t := by
  have hr := p.track_band u i t ⟨0,neg_nonpos.mpr p.radius.le,p.radius.le⟩
  have he : S.toSphere ((L.project S h).curve i t) =
      (⟨L.curve i t, mem_sphere_zero_iff_norm.mpr (L.unit i t)⟩ : S3) :=
    Subtype.ext (L.back_project S h i t)
  simpa only [LinkApprox.ribbon, zero_smul, add_zero, he, SphereFraming.band_zero] using hr

theorem end_pair (i : C) : smoothPair (p.framing 1) i =
    liftPair S (curve (v i) ε) (deriv (curve (v i) ε)) (curve (w i) ε) := by
  have he := lift_pair S (p.field 1) i
  rw [p.core_one, p.field_one] at he
  exact he

theorem tangent_homotopy (i : C) :
    SpherePairHomotopy (smoothPair F i) (smoothPair (p.framing 1) i) := by
  rw [p.end_pair, ← liftPair_project F S h]
  exact (p.straight i).lift S ((L.project S h).smooth i).continuous
    ((L.project S h).periodic i) (curve_smooth _ p.width).continuous (periodic_curve _ _)

end RibbonPath
end LeanK6.Divisibility.Regularization
