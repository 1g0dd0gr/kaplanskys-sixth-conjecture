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
public import LeanK6.LinkInvariants.ClosedBraids.Immersion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Function Topology
open LeanK6.Divisibility.Framing (blackboard correction)
open scoped ContDiff RealInnerProductSpace

variable {g : Perm m} {b : Travel g} {D : Type*}

theorem deriv_back (S : Stereo) (hb : Smooth b) (c : Component g) (t : ℝ) :
    deriv (S.back ∘ circuit b c) t = S.pull (circuit b c t) (deriv (circuit b c) t) :=
  ((S.hasFDerivAt_back _).comp_hasDerivAt t
    ((contDiff_infty_iff_deriv.mp (smooth_circuit hb c)).1 t).hasDerivAt).deriv

def sphere (S : Stereo) (hb : Smooth b) : SphereLink (Component g) where
  curve c := S.back ∘ circuit b c
  periodic c := (periodic_circuit b c).comp _
  smooth c := S.smooth_back.comp ((euclidean hb).smooth c)
  immersed c t := by
    rw [deriv_back S hb]
    intro e
    exact (euclidean hb).immersed c t ((S.injective_pull _)
      (e.trans (map_zero _).symm))
  embedded := fun _ _ _ _ h => circuits_embedded b _ _ _ _ (S.injective_back h)
  unit _ _ := S.unit_back _

theorem avoids (S : Stereo) (hb : Smooth b) : (sphere S hb).Avoids S :=
  fun _ _ => S.back_ne_pole _

theorem projected_curve (S : Stereo) (hb : Smooth b) (c : Component g) :
    ((sphere S hb).project S (avoids S hb)).curve c = circuit b c :=
  funext fun _ => S.forward_back _

theorem smooth_sphere (S : Stereo) (hb : Smooth b) (c : Component g) :
    ContDiff ℝ ∞ ((sphere S hb).curve c) :=
  S.smooth_back.comp (smooth_circuit hb c)

theorem smooth_pulled_board (S : Stereo) (hb : Smooth b) (c : Component g) :
    ContDiff ℝ ∞ (fun t => S.pull (circuit b c t) ((board hb).vector c t)) :=
  ((contDiff_infty_iff_fderiv.mp S.smooth_back).2.comp (smooth_circuit hb c)).clm_apply
    (smooth_blackboard.comp (contDiff_infty_iff_deriv.mp (smooth_circuit hb c)).2)

def sphereBoard (S : Stereo) (hb : Smooth b) : SphereFraming (sphere S hb) where
  vector c t := S.pull (circuit b c t) ((board hb).vector c t)
  periodic c := by
    intro t
    simp only [periodic_circuit b c t, (board hb).periodic c t]
  smooth c := (smooth_pulled_board S hb c).of_le (by simp)
  transverse c t := by
    change LinearIndependent ℝ ![deriv (S.back ∘ circuit b c) t, _]
    rw [deriv_back S hb, linearIndependent_fin2]
    have h := linearIndependent_fin2.mp ((board hb).transverse c t)
    refine ⟨fun e => h.1 (S.injective_pull _ (e.trans (map_zero _).symm)), ?_⟩
    intro a e
    apply h.2 a
    apply S.injective_pull (circuit b c t)
    rw [map_smul]
    exact e
  tangent _ _ := S.pull_tangent _ _

theorem projected_vector (S : Stereo) (hb : Smooth b) (c : Component g) :
    ((sphereBoard S hb).project S (avoids S hb)).vector c = blackboard ∘ deriv (circuit b c) :=
  funext fun _ => S.push_pull _ _

theorem projected_correction (S : Stereo) (hb : Smooth b) (c : Component g) :
    correction (deriv (((sphere S hb).project S (avoids S hb)).curve c))
      (((sphereBoard S hb).project S (avoids S hb)).vector c) = 0 := by
  rw [projected_curve, projected_vector]
  exact correction_zero hb c

def parameter (K : SphereLink D) (x : Circles D) : S3 :=
  ⟨onCircles K.curve x, by
    obtain ⟨c, t⟩ := x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [onCircles_coe K.periodic, mem_sphere_zero_iff_norm]
    exact K.unit c s⟩

theorem parameter_apply (K : SphereLink D) (c : D) (s : ℝ) :
    (parameter K (c, (s : Turn))).val = K.curve c s := onCircles_coe K.periodic c s

theorem parameter_sphere (S : Stereo) (hb : Smooth b) :
    parameter (sphere S hb) = sphereClosed S b := by
  funext ⟨c, t⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  apply Subtype.ext
  rw [parameter_apply, sphereClosed, comp_apply, closed_coe]
  rfl

theorem sphere_embedding (S : Stereo) (hb : Smooth b) :
    IsClosedEmbedding (parameter (sphere S hb)) := by
  rw [parameter_sphere]
  exact sphereClosed_embedding _ _

def Counterclockwise (f : ℝ → E3) : Prop :=
  ∀ t, 0 < f t 0 * deriv f t 1 - f t 1 * deriv f t 0

structure BlackboardBraid [TopologicalSpace D] (S : Stereo) (K : SphereLink D) (F : SphereFraming K) : Prop where
  chart : K.Avoids S
  embedded : IsClosedEmbedding (parameter K)
  smooth : ∀ c, ContDiff ℝ ∞ (K.curve c)
  field : ∀ c, ContDiff ℝ ∞ (F.vector c)
  positive : ∀ c, Counterclockwise ((K.project S chart).curve c)
  frame : ∀ c, (F.project S chart).vector c = blackboard ∘ deriv ((K.project S chart).curve c)

theorem blackboard_braid (S : Stereo) (hb : Smooth b) :
    BlackboardBraid S (sphere S hb) (sphereBoard S hb) := by
  refine ⟨avoids S hb, sphere_embedding S hb, smooth_sphere S hb,
    smooth_pulled_board S hb, ?_, ?_⟩
  · intro c
    rw [projected_curve]
    exact angular_velocity_pos hb c
  · intro c
    rw [projected_curve, projected_vector]

end LeanK6.Divisibility.SpatialBraid
end

