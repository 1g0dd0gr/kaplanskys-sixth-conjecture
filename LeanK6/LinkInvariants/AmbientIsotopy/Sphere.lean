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

public import LeanK6.LinkInvariants.AmbientIsotopy.Bands

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox.SphereFraming
open Ambient Set Function Filter Topology

variable {C : Type*} {L : SphereLink C} (F : SphereFraming L) [TopologicalSpace C]
  [DiscreteTopology C] [Finite C]

theorem exists_ambient_radius (S : Stereo) (h : L.Avoids S) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ c, NearbyFin ((L.project S h).curve c) (v c)) →
      (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
      EmbeddingPath (F.approximation S h v w δ) ∧ ∃ A, F.RealizedBy S h v w δ A := by
  obtain ⟨δ, hd, he, hb⟩ := exists_control (F.project S h) (threshold_pos E3)
  refine ⟨δ, hd, he, ?_⟩
  filter_upwards [hb] with n hn inst v w hv hw
  exact F.ambient_of_control S h v w δ he (hn v w hv hw)

theorem exists_ambient_isotopy :
    ∃ S : Stereo, ∃ h : L.Avoids S, S.Positive ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ c, NearbyFin ((L.project S h).curve c) (v c)) →
      (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
      EmbeddingPath (F.approximation S h v w δ) ∧
      ∃ A : AmbientIsotopy S3, F.RealizedBy S h v w δ A := by
  obtain ⟨S, hS, h⟩ := L.exists_positive_chart
  obtain ⟨δ, hd, _, hb⟩ := F.exists_ambient_radius S h
  exact ⟨S, h, hS, δ, hd, hb⟩

theorem exists_generic_ambient_isotopy :
    ∃ S : Stereo, ∃ h : L.Avoids S, S.Positive ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n], ∀ G : Set (C → Fin n → E3), Dense G →
      ∃ v ∈ G, (∀ c, NearbyFin ((L.project S h).curve c) (v c)) ∧
        Embedded (fun i => polygonFin (v i)) ∧ EmbeddingPath (L.approximation S h v) ∧
        ∀ w : C → Fin n → E3, (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
          EmbeddingPath (F.approximation S h v w δ) ∧
          ∃ A : AmbientIsotopy S3, F.RealizedBy S h v w δ A := by
  obtain ⟨S, h, hS, δ, hd, hp⟩ := F.exists_ambient_isotopy
  refine ⟨S, h, hS, δ, hd, ?_⟩
  filter_upwards [hp, L.eventually_approximation S h, (L.project S h).eventually_embeddedFin]
    with n hp' hl he inst G hG
  obtain ⟨v, hvG, hv⟩ := exists_nearbyFin (L.project S h).curve hG
  refine ⟨v, hvG, hv, ?_, hl v hv, fun w hw => hp' v w hv hw⟩
  simpa only [deformFin_one] using he v hv 1 ⟨zero_le_one, le_rfl⟩

end LeanK6.Divisibility.LinkApprox.SphereFraming
