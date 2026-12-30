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

public import LeanK6.LinkInvariants.AmbientIsotopy.Isotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

namespace Ambient

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : C1Link C E} {δ : ℝ} {n : ℕ} [NeZero n]

theorem onCircles_deformFin (f : C → ℝ → E) (v : C → Fin n → E) (u : ℝ) (p : Circles C) :
    onCircles (fun i => deformFin (f i) (v i) u) p =
      blend (onCircles f p) (onCircles (fun i => polygonFin (v i)) p) u := rfl

theorem onBands_deformFin (f g : C → ℝ → E) (v w : C → Fin n → E) (u : ℝ) (p : Bands C δ) :
    onBands δ (fun i => deformFin (f i) (v i) u) (fun i => deformFin (g i) (w i) u) p =
      onBands δ f g p + u •
        (onBands δ (fun i => polygonFin (v i)) (fun i => polygonFin (w i)) p - onBands δ f g p) := by
  rw [onBands, onCircles_deformFin, onCircles_deformFin, onBands, onBands]
  unfold blend
  module

variable [TopologicalSpace C] [DiscreteTopology C] [Finite C] [FiniteDimensional ℝ E]

theorem band_shift (F : Framing L) (v w : C → Fin n → E) (he : RibbonEmbedded L.curve F.vector δ)
    (hb : RelativeBound (threshold E) (onBands δ L.curve F.vector)
      (onBands δ (fun i => polygonFin (v i)) (fun i => polygonFin (w i)))) :
    ∃ d : Shift E, ∀ u : unitInterval, ∀ p : Bands C δ,
      d.act u (onBands δ L.curve F.vector p) =
        onBands δ (fun i => deformFin (L.curve i) (v i) u)
          (fun i => deformFin (F.vector i) (w i) u) p := by
  have hx := continuous_onBands δ L.periodic F.periodic
    (fun i => (L.smooth i).continuous) (fun i => (F.smooth i).continuous)
  have hy := continuous_onBands δ (fun i => periodic_polygonFin (v i))
    (fun i => periodic_polygonFin (w i)) (fun _ => continuous_polygonFin _)
    (fun _ => continuous_polygonFin _)
  obtain ⟨d, hd⟩ := extend_drift hx hy (he.injective L.periodic F.periodic) hb
  refine ⟨d, fun u p => ?_⟩
  rw [Shift.act, hd, onBands_deformFin]

end Ambient

theorem AmbientIsotopy.embeddingPath {X D : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace D] [CompactSpace D] {f : ℝ → D → X} (A : AmbientIsotopy X)
    (hc : Continuous (uncurry f)) (hi : Injective (f 0))
    (ha : ∀ u : unitInterval, ∀ p : D, A.flow u (f 0 p) = f u p) :
    EmbeddingPath f := by
  refine ⟨hc, fun u hu => ?_⟩
  have hc' : Continuous (f u) := hc.comp (continuous_const.prodMk continuous_id)
  apply hc'.isClosedEmbedding
  intro p q he
  exact hi ((A.flow ⟨u, hu⟩).injective
    ((ha ⟨u, hu⟩ p).trans (he.trans (ha ⟨u, hu⟩ q).symm)))

namespace SphereFraming
open Ambient

variable {C : Type*} {L : SphereLink C} (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
  {n : ℕ} [NeZero n] (v w : C → Fin n → E3) (δ : ℝ)

def RealizedBy (A : AmbientIsotopy S3) : Prop :=
  (∀ u : unitInterval, ∀ p : Bands C δ,
    A.flow u (F.approximation S h v w δ 0 p) = F.approximation S h v w δ u p) ∧
  (∃ U : Set S3, IsOpen U ∧ S.north ∈ U ∧ ∀ u : unitInterval, EqOn (A.flow u) id U)

theorem realizes_core (hd : 0 ≤ δ) {A : AmbientIsotopy S3} (ha : F.RealizedBy S h v w δ A)
    (u : unitInterval) (i : C) (s : ℝ) :
    A.flow u (L.approximation S h v 0 (i, (s : AddCircle (1 : ℝ)))) =
      L.approximation S h v u (i, (s : AddCircle (1 : ℝ))) := by
  rw [← F.approximation_core S h v w δ 0 i s hd, ← F.approximation_core S h v w δ u i s hd]
  exact ha.1 u _

theorem realizes_band {A : AmbientIsotopy S3} (ha : F.RealizedBy S h v w δ A)
    (u : unitInterval) (i : C) (s : ℝ) (a : Icc (-δ) δ) :
    A.flow u (S.toSphere (ribbon ((L.project S h).curve i) ((F.project S h).vector i) s a)) =
      S.toSphere (ribbon (deformFin ((L.project S h).curve i) (v i) u)
        (deformFin ((F.project S h).vector i) (w i) u) s a) := by
  have he := ha.1 u ((i, (s : AddCircle (1 : ℝ))), a)
  have e (r : ℝ) : F.approximation S h v w δ r ((i, (s : AddCircle (1 : ℝ))), a) =
      S.toSphere (ribbon (deformFin ((L.project S h).curve i) (v i) r)
        (deformFin ((F.project S h).vector i) (w i) r) s a) :=
    Subtype.ext (F.approximation_apply S h v w δ r i s a)
  rwa [e, e, deformFin_zero, deformFin_zero] at he

theorem realizes_polygon {A : AmbientIsotopy S3} (ha : F.RealizedBy S h v w δ A)
    (i : C) (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : Icc (-δ) δ) :
    A.flow 1 (S.toSphere (ribbon ((L.project S h).curve i) ((F.project S h).vector i)
      (((k.val : ℝ) + t) / n) a)) =
    S.toSphere (blend (v i k) (v i (k + 1)) t + a.val • blend (w i k) (w i (k + 1)) t) := by
  rw [F.realizes_band S h v w δ ha, Set.Icc.coe_one, deformFin_one, deformFin_one, ribbon,
    polygonFin_edge _ k ht, polygonFin_edge _ k ht]

variable [TopologicalSpace C] [DiscreteTopology C] [Finite C]

theorem ambient_of_control
    (he : RibbonEmbedded (L.project S h).curve (F.project S h).vector δ)
    (hb : RelativeBound (threshold E3) (onBands δ (L.project S h).curve (F.project S h).vector)
      (onBands δ (fun i => polygonFin (v i)) (fun i => polygonFin (w i)))) :
    EmbeddingPath (F.approximation S h v w δ) ∧ ∃ A, F.RealizedBy S h v w δ A := by
  obtain ⟨d, hd⟩ := band_shift (F.project S h) v w he hb
  let X := onBands δ (L.project S h).curve (F.project S h).vector
  have hstart (p : Bands C δ) :
      F.approximation S h v w δ 0 p = S.toSphere (X p) := by
    simp only [approximation, comp_apply, deformFin_zero]
    rfl
  have ha : F.RealizedBy S h v w δ (d.isotopy S) := by
    refine ⟨fun u p => ?_, d.isotopy_fixed_open S⟩
    rw [hstart, d.isotopy_toSphere]
    exact congrArg S.toSphere (hd u p)
  have hc : Continuous (uncurry (F.approximation S h v w δ)) :=
    S.continuous_toSphere.comp (continuous_onBands_deformFin v w δ (L.project S h).periodic
      (F.project S h).periodic (fun i => ((L.project S h).smooth i).continuous)
      (fun i => ((F.project S h).smooth i).continuous))
  refine ⟨(d.isotopy S).embeddingPath hc ?_ ha.1, d.isotopy S, ha⟩
  intro p q heq
  rw [hstart, hstart] at heq
  exact he.injective (L.project S h).periodic (F.project S h).periodic
    (S.injective_toSphere heq)

end SphereFraming

end LeanK6.Divisibility.LinkApprox
