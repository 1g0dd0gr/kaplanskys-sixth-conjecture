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

public import LeanK6.LinkInvariants.Framing.Sign
public import LeanK6.LinkInvariants.Framing.Comparison
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set Filter Topology
open scoped RealInnerProductSpace

abbrev SpherePair := E4 × E4 × E4

def ValidSpherePair (p : SpherePair) : Prop :=
  ‖p.1‖ = 1 ∧ ⟪p.1, p.2.1⟫ = 0 ∧ ⟪p.1, p.2.2⟫ = 0 ∧
    LinearIndependent ℝ ![p.2.1, p.2.2]

def SpherePairHomotopy (p q : ℝ → SpherePair) : Prop :=
  ∃ (hp : Continuous p) (hq : Continuous q),
    ContinuousMap.HomotopicWith ⟨p, hp⟩ ⟨q, hq⟩
      (fun r => Periodic r 1 ∧ ∀ t, ValidSpherePair (r t))

theorem SpherePairHomotopy.trans {p q r : ℝ → SpherePair}
    (h : SpherePairHomotopy p q) (h' : SpherePairHomotopy q r) : SpherePairHomotopy p r := by
  obtain ⟨hp, _, h⟩ := h
  obtain ⟨_, hr, h'⟩ := h'
  exact ⟨hp, hr, h.trans h'⟩

theorem SpherePairHomotopy.path {p q : ℝ → SpherePair} (h : SpherePairHomotopy p q) :
    ∃ H : unitInterval → ℝ → SpherePair, Continuous (uncurry H) ∧
      (∀ u, Periodic (H u) 1) ∧ (∀ u t, ValidSpherePair (H u t)) ∧ H 0 = p ∧ H 1 = q := by
  obtain ⟨_, _, ⟨H⟩⟩ := h
  exact ⟨fun u t => H (u, t), H.continuous, fun u => (H.prop u).1,
    fun u => (H.prop u).2, funext H.apply_zero, funext H.apply_one⟩

theorem SpherePairHomotopy.make {H : unitInterval → ℝ → SpherePair}
    (hc : Continuous (uncurry H)) (hp : ∀ u, Periodic (H u) 1)
    (hv : ∀ u t, ValidSpherePair (H u t)) : SpherePairHomotopy (H 0) (H 1) := by
  have h (u : unitInterval) : Continuous (H u) :=
    hc.comp ((continuous_const (y := u)).prodMk continuous_id)
  refine ⟨h 0, h 1, ⟨{
    toFun := uncurry H
    continuous_toFun := hc
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := fun u => ⟨hp u, hv u⟩ }⟩⟩

def liftPair (S : Stereo) (x d v : ℝ → E3) (t : ℝ) : SpherePair :=
  (S.back (x t), S.pull (x t) (d t), S.pull (x t) (v t))

theorem valid_liftPair (S : Stereo) (x d v : ℝ → E3) (t : ℝ)
    (h : LinearIndependent ℝ ![d t, v t]) : ValidSpherePair (liftPair S x d v t) := by
  refine ⟨S.unit_back _, S.pull_tangent _ _, S.pull_tangent _ _, ?_⟩
  have hi := h.map' (S.pull (x t)).toLinearMap (LinearMap.ker_eq_bot.mpr (S.injective_pull _))
  have he : (S.pull (x t)).toLinearMap ∘ ![d t, v t] =
      ![S.pull (x t) (d t), S.pull (x t) (v t)] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hi
  exact hi

theorem liftPair_homotopy (S : Stereo) {x d v : unitInterval → ℝ → E3}
    (hx : Continuous (uncurry x)) (hd : Continuous (uncurry d)) (hv : Continuous (uncurry v))
    (px : ∀ u, Periodic (x u) 1) (pd : ∀ u, Periodic (d u) 1) (pv : ∀ u, Periodic (v u) 1)
    (ht : ∀ u t, LinearIndependent ℝ ![d u t, v u t]) :
    SpherePairHomotopy (liftPair S (x 0) (d 0) (v 0)) (liftPair S (x 1) (d 1) (v 1)) := by
  let H (p : unitInterval × ℝ) := liftPair S (x p.1) (d p.1) (v p.1) p.2
  have hc : Continuous S.pull :=
    ((S.smooth_back (m := 1 + 1)).fderiv_right (m := 1) le_rfl).continuous
  have hH : Continuous H := ((S.smooth_back (m := 1)).continuous.comp hx).prodMk
    (((hc.comp hx).clm_apply hd).prodMk ((hc.comp hx).clm_apply hv))
  refine SpherePairHomotopy.make (H := fun u => liftPair S (x u) (d u) (v u))
    hH ?_ (fun u t => valid_liftPair S _ _ _ t (ht u t))
  intro u t
  rw [liftPair, px, pd, pv, liftPair]

variable {x y d g D W : ℝ → E3}

theorem StraightComparison.lift (h : StraightComparison d g D W) (S : Stereo)
    (hx : Continuous x) (px : Periodic x 1) (hy : Continuous y) (py : Periodic y 1) :
    SpherePairHomotopy (liftPair S x d g) (liftPair S y D W) := by
  simpa only [linearPath_zero, linearPath_one] using
    liftPair_homotopy S (continuous_linearPath hx hy) h.continuous_direction h.continuous_field
      (periodic_linearPath px py) h.periodic_direction h.periodic_field (fun u => h.transverse u u)

theorem FieldHomotopy.lift (h : FieldHomotopy D g W) (S : Stereo)
    (hx : Continuous x) (px : Periodic x 1) (hd : Continuous D) (pd : Periodic D 1) :
    SpherePairHomotopy (liftPair S x D g) (liftPair S x D W) := by
  obtain ⟨U, hc, hp, ht, rfl, rfl⟩ := h
  exact liftPair_homotopy S (x := fun _ => x) (d := fun _ => D)
    (hx.comp continuous_snd) (hd.comp continuous_snd) hc (fun _ => px) (fun _ => pd) hp ht

variable {C : Type*} {L : SphereLink C} (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)

def smoothPair (i : C) (t : ℝ) : SpherePair :=
  (L.curve i t, deriv (L.curve i) t, F.vector i t)

theorem liftPair_project (i : C) :
    liftPair S ((L.project S h).curve i) (deriv ((L.project S h).curve i))
      ((F.project S h).vector i) = smoothPair F i := by
  funext t
  rw [liftPair, L.back_project, F.pull_project, L.project_deriv, L.project_curve,
    S.pull_push (L.unit _ _) (h _ _) (L.derivative_tangent _ _)]
  rfl

variable {n : ℕ} [NeZero n]

def polygonPair (v w : Fin n → E3) : ℝ → SpherePair :=
  liftPair S (roundedField v) (roundedDirection v) (roundedField w)

def correctedPair (v : Fin n → E3) (k : ℤ) : ℝ → SpherePair :=
  liftPair S (roundedField v) (roundedDirection v) (twistedBoard (roundedDirection v) k)

variable {v w : Fin n → E3} {i : C}

theorem PolygonComparison.to_polygon
    (hc : PolygonComparison (deriv ((L.project S h).curve i)) ((F.project S h).vector i) v w) :
    SpherePairHomotopy (smoothPair F i) (polygonPair S v w) := by
  rw [← liftPair_project F S h]
  exact hc.straight.lift S (((L.project S h).smooth i).continuous)
    ((L.project S h).periodic i) (continuous_roundedField _) (periodic_roundedField _)

theorem PolygonComparison.to_corrected (hc : PolygonComparison d g v w) :
    SpherePairHomotopy (polygonPair S v w) (correctedPair S v (polygonCorrection v g)) :=
  hc.comparison.lift S (continuous_roundedField _) (periodic_roundedField _)
    (continuous_roundedDirection _) (periodic_roundedDirection _)

theorem PolygonComparison.spherical
    (hc : PolygonComparison (deriv ((L.project S h).curve i)) ((F.project S h).vector i) v w) :
    SpherePairHomotopy (smoothPair F i)
      (correctedPair S v (polygonCorrection v ((F.project S h).vector i))) :=
  (hc.to_polygon F S h).trans (hc.to_corrected S)

end LeanK6.Divisibility.Framing
