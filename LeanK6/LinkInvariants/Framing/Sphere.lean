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

public import LeanK6.LinkInvariants.Framing.Pause

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility
open LinkApprox Framing Function Set Filter Topology

variable {C : Type*} {L : SphereLink C} {F : SphereFraming L} {S : Stereo}
    {h : L.Avoids S} {n : ℕ} [NeZero n] {v w : C → Fin n → E3}

def LinkApprox.SphereFraming.corrections (F : SphereFraming L) (S : Stereo)
    (h : L.Avoids S) (v : C → Fin n → E3) (i : C) : ℤ :=
  polygonCorrection (v i) ((F.project S h).vector i)

namespace Framing

def CorrectionWorks (v w : C → Fin n → E3) (k : C → ℤ) : Prop :=
  ∀ i, FieldHomotopy (roundedDirection (v i)) (roundedField (w i))
    (twistedBoard (roundedDirection (v i)) (k i))

structure ProjectedFraming (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (v w : C → Fin n → E3) : Prop where
  positive : S.Positive
  component : ∀ i, PolygonComparison (deriv ((L.project S h).curve i))
    ((F.project S h).vector i) (v i) (w i)

namespace ProjectedFraming

variable (a : ProjectedFraming F S h v w)

include a

theorem works_iff (k : C → ℤ) : CorrectionWorks v w k ↔ F.corrections S h v = k := by
  constructor
  · intro hw
    exact funext fun i => ((a.component i).twist (k i)).mp (hw i)
  · rintro rfl
    exact fun i => (a.component i).comparison

theorem works : CorrectionWorks v w (F.corrections S h v) := (a.works_iff _).mpr rfl

theorem unique : ∃! k : C → ℤ, CorrectionWorks v w k :=
  ⟨_, a.works, fun k hk => ((a.works_iff k).mp hk).symm⟩

theorem winding (i : C) :
    HasWinding (normalLoop (roundedDirection (v i)) (roundedField (w i)))
      (F.corrections S h v i) := (a.component i).winding

theorem winding_eq (i : C) :
    correction (roundedDirection (v i)) (roundedField (w i)) = F.corrections S h v i :=
  (a.component i).correction_eq

theorem smooth_iff (i : C) (k : ℤ) :
    FieldHomotopy (roundedDirection (v i)) ((F.project S h).vector i)
      (twistedBoard (roundedDirection (v i)) k) ↔ F.corrections S h v i = k :=
  (a.component i).twist_original k

theorem independent {w' : C → Fin n → E3} (a' : ProjectedFraming F S h v w') (i : C) :
    FieldHomotopy (roundedDirection (v i)) (roundedField (w i)) (roundedField (w' i)) :=
  (a.component i).independent (a'.component i)

theorem spherical (i : C) :
    SpherePairHomotopy (smoothPair F i) (correctedPair S (v i) (F.corrections S h v i)) :=
  (a.component i).spherical F S h

theorem orientation (i : C) (t : ℝ) :
    let d := roundedDirection (v i) t
    0 < Stereo.basis4.det (outward S (roundedField (v i) t) ![d, blackboard d, quarterTurn d]) :=
  positive_outward a.positive _ ((a.component i).direction.nonvertical t)

end ProjectedFraming
end Framing

namespace LinkApprox.SphereFraming

variable (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) [Finite C]

theorem eventually_components :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      (∀ i, ProjectedRegular (v i)) →
      ∀ i, PolygonComparison (deriv ((L.project S h).curve i))
        ((F.project S h).vector i) (v i) (w i) := by
  let l := L.project S h
  let g := F.project S h
  have hall := eventually_all.mpr (fun i => eventually_polygonComparison
    (l.smooth i) (l.periodic i) (g.smooth i).continuous (g.periodic i) (g.transverse i))
  filter_upwards [hall] with n hn inst v w hv hw hr i
  exact hn i (v i) (w i) (hv i) (hw i) (hr i)

theorem eventually_corrected (hs : S.Positive) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      (∀ i, ProjectedRegular (v i)) → ProjectedFraming F S h v w := by
  filter_upwards [F.eventually_components S h] with n hn inst v w hv hw hr
  exact ⟨hs, hn v w hv hw hr⟩

theorem eventually_unique_correction (hs : S.Positive) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      (∀ i, ProjectedRegular (v i)) →
      (∃! k : C → ℤ, CorrectionWorks v w k) ∧
      CorrectionWorks v w (F.corrections S h v) ∧
      ∀ i, SpherePairHomotopy (smoothPair F i) (correctedPair S (v i) (F.corrections S h v i)) := by
  filter_upwards [F.eventually_corrected S h hs] with n hn inst v w hv hw hr
  have a := hn v w hv hw hr
  exact ⟨a.unique, a.works, a.spherical⟩

variable [TopologicalSpace C] [DiscreteTopology C]

theorem corrected_ambient_radius (hs : S.Positive) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      (∀ i, ProjectedRegular (v i)) →
      ProjectedFraming F S h v w ∧ EmbeddingPath (F.approximation S h v w δ) ∧
      ∃ A : AmbientIsotopy S3, F.RealizedBy S h v w δ A := by
  obtain ⟨δ, hd, he, ha⟩ := F.exists_ambient_radius S h
  refine ⟨δ, hd, he, ?_⟩
  filter_upwards [ha, F.eventually_corrected S h hs] with n hn hc inst v w hv hw hr
  exact ⟨hc v w hv hw hr, hn v w hv hw⟩

end LinkApprox.SphereFraming
end LeanK6.Divisibility
