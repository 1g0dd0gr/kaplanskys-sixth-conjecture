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

public import LeanK6.LinkInvariants.Framing.Regular
public import LeanK6.LinkInvariants.Framing.Control

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set Filter Topology

structure StraightComparison (d g D W : ℝ → E3) : Prop where
  continuous_direction : Continuous (uncurry (linearPath d D))
  periodic_direction : ∀ u, Periodic (linearPath d D u) 1
  continuous_field : Continuous (uncurry (linearPath g W))
  periodic_field : ∀ u, Periodic (linearPath g W u) 1
  transverse : ∀ u a t, LinearIndependent ℝ ![linearPath d D u t, linearPath g W a t]

namespace StraightComparison

variable {d g D W : ℝ → E3} (h : StraightComparison d g D W)

include h

theorem homotopy :
    ∃ p q : unitInterval → ℝ → E3, Continuous (uncurry p) ∧ Continuous (uncurry q) ∧
      (∀ u, Periodic (p u) 1) ∧ (∀ u, Periodic (q u) 1) ∧
      (∀ u t, LinearIndependent ℝ ![p u t, q u t]) ∧
      p 0 = d ∧ q 0 = g ∧ p 1 = D ∧ q 1 = W :=
  ⟨_, _, h.continuous_direction, h.continuous_field, h.periodic_direction, h.periodic_field,
    fun u => h.transverse u u, linearPath_zero _ _, linearPath_zero _ _,
    linearPath_one _ _, linearPath_one _ _⟩

theorem fieldHomotopy : FieldHomotopy D g W := by
  refine ⟨_, h.continuous_field, h.periodic_field, ?_, linearPath_zero _ _, linearPath_one _ _⟩
  simpa only [linearPath_one] using h.transverse 1

theorem field (a : unitInterval) : TransverseField D (linearPath g W a) := by
  refine ⟨h.continuous_field.comp (continuous_const.prodMk continuous_id), h.periodic_field a, ?_⟩
  simpa only [linearPath_one] using h.transverse 1 a

theorem start_field : TransverseField D g := by
  simpa only [linearPath_zero] using h.field 0

theorem end_field : TransverseField D W := by
  simpa only [linearPath_one] using h.field 1

theorem invariant (hn : ∀ u t, Nonvertical (linearPath d D u t)) :
    correction d g = correction D W := by
  simpa only [linearPath_zero, linearPath_one] using
    correction_invariant h.continuous_direction h.continuous_field
      h.periodic_direction h.periodic_field hn (fun u => h.transverse u u) 0 1

end StraightComparison

variable {d f g : ℝ → E3} {n : ℕ} [NeZero n] {v w : Fin n → E3}

def polygonCorrection (v : Fin n → E3) (g : ℝ → E3) : ℤ :=
  correction (roundedDirection v) g

structure PolygonComparison (d g : ℝ → E3) (v w : Fin n → E3) : Prop where
  regular : ProjectedRegular v
  straight : StraightComparison d g (roundedDirection v) (roundedField w)

namespace PolygonComparison

variable (h : PolygonComparison d g v w)

include h

theorem direction : RegularDirection (roundedDirection v) := h.regular.direction

theorem transverse : TransverseField (roundedDirection v) (roundedField w) := h.straight.end_field

theorem correction_eq :
    correction (roundedDirection v) (roundedField w) = polygonCorrection v g :=
  (h.straight.fieldHomotopy.correction_eq h.direction).symm

theorem winding :
    HasWinding (normalLoop (roundedDirection v) (roundedField w)) (polygonCorrection v g) := by
  rw [← h.correction_eq]
  exact h.direction.hasWinding h.transverse

theorem twist (k : ℤ) :
    FieldHomotopy (roundedDirection v) (roundedField w) (twistedBoard (roundedDirection v) k) ↔
      polygonCorrection v g = k := by
  rw [twist_iff h.direction h.transverse, h.correction_eq]

theorem twist_original (k : ℤ) :
    FieldHomotopy (roundedDirection v) g (twistedBoard (roundedDirection v) k) ↔
      polygonCorrection v g = k :=
  twist_iff h.direction h.straight.start_field k

theorem comparison :
    FieldHomotopy (roundedDirection v) (roundedField w)
      (twistedBoard (roundedDirection v) (polygonCorrection v g)) :=
  (h.twist _).mpr rfl

theorem unique :
    ∃! k : ℤ, FieldHomotopy (roundedDirection v) (roundedField w)
      (twistedBoard (roundedDirection v) k) :=
  unique_twist h.direction h.transverse

theorem independent {w' : Fin n → E3} (h' : PolygonComparison d g v w') :
    FieldHomotopy (roundedDirection v) (roundedField w) (roundedField w') :=
  (fieldHomotopy_iff h.direction h.transverse h'.transverse).mpr
    (h.correction_eq.trans h'.correction_eq.symm)

theorem transverse_corner (k : Fin n) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![blend (velocity v (k - 1)) (velocity v k) u, w k] := by
  have ht := h.transverse.transverse ((k.val + u / 2) / n)
  rw [(rounded_corner v w k hu).1, (rounded_corner v w k hu).2] at ht
  exact ht

theorem transverse_edge (k : Fin n) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![velocity v k, blend (w k) (w (k + 1)) u] := by
  have ht := h.transverse.transverse ((k.val + (1 + u) / 2) / n)
  rw [(rounded_edge v w k hu).1, (rounded_edge v w k hu).2] at ht
  exact ht

end PolygonComparison

theorem eventually_straight (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hg : Continuous g) (hq : Periodic g 1)
    (hi : ∀ t, LinearIndependent ℝ ![deriv f t, g t]) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : Fin n → E3, NearbyFin f v → NearbyFin g w →
      StraightComparison (deriv f) g (roundedDirection v) (roundedField w) := by
  filter_upwards [eventually_rounded_transverse hf hp hg hq hi] with n hn inst v w hv hw
  exact ⟨continuous_linearPath hf.continuous_deriv_one (continuous_roundedDirection _),
    periodic_linearPath (periodic_derivative hp) (periodic_roundedDirection _),
    continuous_linearPath hg (continuous_roundedField _),
    periodic_linearPath hq (periodic_roundedField _), hn v w hv hw⟩

theorem eventually_polygonComparison (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hg : Continuous g) (hq : Periodic g 1)
    (hi : ∀ t, LinearIndependent ℝ ![deriv f t, g t]) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : Fin n → E3, NearbyFin f v → NearbyFin g w →
      ProjectedRegular v → PolygonComparison (deriv f) g v w := by
  filter_upwards [eventually_straight hf hp hg hq hi] with n hn inst v w hv hw he
  exact ⟨he, hn v w hv hw⟩

theorem eventually_correction_eq_smooth (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hg : Continuous g) (hq : Periodic g 1) (hi : ∀ t, LinearIndependent ℝ ![deriv f t, g t])
    (hr : ∀ t, Nonvertical (deriv f t)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : Fin n → E3, NearbyFin f v → NearbyFin g w →
      RegularDirection (roundedDirection v) ∧
      correction (roundedDirection v) (roundedField w) = correction (deriv f) g := by
  have hP (x : ℝ) : ∀ᶠ y : E3 × E3 in 𝓝 (deriv f x, g x), Nonvertical y.1 :=
    ((continuous_xySq.comp continuous_fst).tendsto _).eventually (Ioi_mem_nhds (hr x))
  filter_upwards [eventually_straight hf hp hg hq hi,
    eventually_rounded_pair hf hp hg hq (P := fun d _ => Nonvertical d) hP]
    with n hn hP' inst v w hv hw
  have hne (u : unitInterval) := hP' v w hv hw u 0
  refine ⟨⟨continuous_roundedDirection _, periodic_roundedDirection _, ?_⟩,
    ((hn v w hv hw).invariant hne).symm⟩
  simpa only [linearPath_one] using hne 1

end LeanK6.Divisibility.Framing
