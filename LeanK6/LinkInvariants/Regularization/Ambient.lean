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

public import LeanK6.LinkInvariants.Regularization.Control
public import LeanK6.LinkInvariants.Regularization.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Ambient Set Function Filter Topology

variable {C : Type*} {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {ε δ : ℝ}

def track (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (v w : C → Fin n → E3) (ε δ u : ℝ) (p : Bands C δ) : S3 :=
  S.toSphere (blend (onBands δ (L.project S h).curve (F.project S h).vector p)
    (onBands δ (fun i => curve (v i) ε) (fun i => curve (w i) ε) p) u)

theorem track_apply (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (v w : C → Fin n → E3) (ε δ : ℝ) (u : unitInterval) (i : C) (t : ℝ) (a : Icc (-δ) δ) :
    track F S h v w ε δ u ((i, (t : AddCircle (1 : ℝ))), a) =
      S.toSphere (ribbon (linearPath ((L.project S h).curve i) (curve (v i) ε) u)
        (linearPath ((F.project S h).vector i) (curve (w i) ε) u) t a) := by
  rw [track, onBands_coe (L.project S h).periodic (F.project S h).periodic,
    onBands_coe (fun i => periodic_curve (v i) ε) (fun i => periodic_curve (w i) ε)]
  apply congrArg S.toSphere
  unfold ribbon linearPath blend
  module

def Carries (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (v w : C → Fin n → E3) (ε δ : ℝ) (A : AmbientIsotopy S3) : Prop :=
  (∀ u : unitInterval, ∀ p : Bands C δ, A.flow u (track F S h v w ε δ 0 p) =
    track F S h v w ε δ u p) ∧
  (∃ U : Set S3, IsOpen U ∧ S.north ∈ U ∧ ∀ u : unitInterval, EqOn (A.flow u) id U)

variable {A : AmbientIsotopy S3}

theorem Carries.band (ha : Carries F S h v w ε δ A) (u : unitInterval)
    (i : C) (t : ℝ) (a : Icc (-δ) δ) :
    A.flow u (S.toSphere (ribbon ((L.project S h).curve i) ((F.project S h).vector i) t a)) =
      S.toSphere (ribbon (linearPath ((L.project S h).curve i) (curve (v i) ε) u)
        (linearPath ((F.project S h).vector i) (curve (w i) ε) u) t a) := by
  have he := ha.1 u ((i,(t : AddCircle (1 : ℝ))),a)
  rw [track_apply, ← Set.Icc.coe_zero, track_apply, linearPath_zero, linearPath_zero] at he
  exact he

theorem Carries.endpoint (ha : Carries F S h v w ε δ A) (i : C) (t : ℝ) (a : Icc (-δ) δ) :
    A.flow 1 (S.toSphere (ribbon ((L.project S h).curve i) ((F.project S h).vector i) t a)) =
      S.toSphere (ribbon (curve (v i) ε) (curve (w i) ε) t a) := by
  rw [ha.band, linearPath_one, linearPath_one]

theorem Carries.ribbon (ha : Carries F S h v w ε δ A) (u : unitInterval)
    (he : RibbonEmbedded (L.project S h).curve (F.project S h).vector δ) :
    RibbonEmbedded (fun i => linearPath ((L.project S h).curve i) (curve (v i) ε) u)
      (fun i => linearPath ((F.project S h).vector i) (curve (w i) ε) u) δ := by
  intro i j s t a b ha' hb eq
  have hx := ha.band u i s ⟨a,abs_le.mp ha'⟩
  have hy := ha.band u j t ⟨b,abs_le.mp hb⟩
  apply he i j s t a b ha' hb
  apply S.injective_toSphere
  apply (A.flow u).injective
  exact hx.trans ((congrArg S.toSphere eq).trans hy.symm)

variable [TopologicalSpace C] [DiscreteTopology C] [Finite C]

theorem ambient_of_relative (he : Width ε)
    (hr : RibbonEmbedded (L.project S h).curve (F.project S h).vector δ)
    (hb : RelativeBound (threshold E3) (onBands δ (L.project S h).curve (F.project S h).vector)
      (onBands δ (fun i => curve (v i) ε) (fun i => curve (w i) ε))) :
    EmbeddingPath (track F S h v w ε δ) ∧ ∃ A, Carries F S h v w ε δ A := by
  let X := onBands δ (L.project S h).curve (F.project S h).vector
  let Y := onBands δ (fun i => curve (v i) ε) (fun i => curve (w i) ε)
  have hx : Continuous X := continuous_onBands δ (L.project S h).periodic (F.project S h).periodic
    (fun i => ((L.project S h).smooth i).continuous)
    (fun i => ((F.project S h).smooth i).continuous)
  have hy : Continuous Y := continuous_onBands δ (fun i => periodic_curve (v i) ε)
    (fun i => periodic_curve (w i) ε) (fun _ => (curve_smooth _ he).continuous)
    (fun _ => (curve_smooth _ he).continuous)
  have hi : Injective X := hr.injective (L.project S h).periodic (F.project S h).periodic
  obtain ⟨d,hd⟩ := extend_drift hx hy hi hb
  have hstart (p : Bands C δ) : track F S h v w ε δ 0 p = S.toSphere (X p) := by
    rw [track, blend_zero]
  have ha : Carries F S h v w ε δ (d.isotopy S) := by
    refine ⟨fun u p => ?_,d.isotopy_fixed_open S⟩
    rw [hstart, d.isotopy_toSphere, track]
    apply congrArg S.toSphere
    change d.act u (X p) = blend (X p) (Y p) u
    rw [Shift.act, hd, blend]
    module
  have hc : Continuous (uncurry (track F S h v w ε δ)) :=
    S.continuous_toSphere.comp (((continuous_const.sub continuous_fst).smul
      (hx.comp continuous_snd)).add (continuous_fst.smul (hy.comp continuous_snd)))
  refine ⟨(d.isotopy S).embeddingPath hc ?_ ha.1, d.isotopy S, ha⟩
  intro p q heq
  rw [hstart, hstart] at heq
  exact hi (S.injective_toSphere heq)

theorem exists_ambient (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) :
    ∃ δ : ℝ, 0 < δ ∧ RibbonEmbedded (L.project S h).curve (F.project S h).vector δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      ∀ ε, Width ε → EmbeddingPath (track F S h v w ε δ) ∧ ∃ A, Carries F S h v w ε δ A := by
  obtain ⟨δ,hd,hr,hb⟩ := exists_smooth_control (F.project S h) (threshold_pos E3)
  refine ⟨δ,hd,hr,?_⟩
  filter_upwards [hb] with m hm inst v w hv hw ε he
  exact ambient_of_relative he hr (hm ε he v w hv hw)

end LeanK6.Divisibility.Regularization
