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

public import LeanK6.LinkInvariants.SmoothApproximation.Orientation
public import LeanK6.LinkInvariants.SmoothApproximation.Sampling
public import LeanK6.LinkInvariants.SmoothApproximation.Circles
public import LeanK6.LinkInvariants.SmoothApproximation.Edges

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology Metric

abbrev S3 := sphere (0 : E4) 1

def Stereo.toSphere (S : Stereo) (z : E3) : S3 :=
  ⟨S.back z, mem_sphere_zero_iff_norm.mpr (S.unit_back z)⟩

theorem Stereo.continuous_toSphere (S : Stereo) : Continuous S.toSphere :=
  (S.smooth_back (m := 1)).continuous.subtype_mk _

theorem Stereo.injective_toSphere (S : Stereo) : Injective S.toSphere :=
  fun _ _ h => S.injective_back (congrArg Subtype.val h)

theorem EmbeddingPath.postcomp {D Y Z : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z] {h : ℝ → D → Y}
    (hh : EmbeddingPath h) {f : Y → Z} (hf : Continuous f) (hi : Injective f) :
    EmbeddingPath (fun u => f ∘ h u) :=
  ⟨hf.comp hh.1, fun u hu => (hf.comp (hh.2 u hu).continuous).isClosedEmbedding
    (hi.comp (hh.2 u hu).injective)⟩

variable {C : Type*} {n : ℕ} [NeZero n]

namespace SphereLink

variable (L : SphereLink C) (S : Stereo) (h : L.Avoids S) (v : C → Fin n → E3)

def approximation (u : ℝ) : Circles C → S3 :=
  S.toSphere ∘ onCircles (fun i => deformFin ((L.project S h).curve i) (v i) u)

theorem approximation_apply (u : ℝ) (i : C) (s : ℝ) :
    (L.approximation S h v u (i, (s : AddCircle (1 : ℝ))) : E4) =
      S.back (deformFin ((L.project S h).curve i) (v i) u s) := by
  unfold approximation
  rw [comp_apply, onCircles_coe (fun j => periodic_deformFin ((L.project S h).periodic j) (v j) u)]
  rfl

theorem approximation_zero (i : C) (s : ℝ) :
    (L.approximation S h v 0 (i, (s : AddCircle (1 : ℝ))) : E4) = L.curve i s := by
  rw [L.approximation_apply, deformFin_zero, L.back_project]

theorem approximation_one_edge (i : C) (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    S.forward (L.approximation S h v 1
      (i, ((((k.val : ℝ) + t) / n : ℝ) : AddCircle (1 : ℝ))) : E4) =
      blend (v i k) (v i (k + 1)) t := by
  rw [L.approximation_apply, S.forward_back, deformFin_one, polygonFin_edge _ _ ht]

variable [TopologicalSpace C] [DiscreteTopology C] [Finite C]

theorem eventually_approximation :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v : C → Fin n → E3,
      (∀ c, NearbyFin ((L.project S h).curve c) (v c)) →
      EmbeddingPath (L.approximation S h v) := by
  filter_upwards [(L.project S h).eventually_embeddingPathFin] with n hn inst v hv
  exact (hn v hv).postcomp S.continuous_toSphere S.injective_toSphere

theorem exists_approximation :
    ∃ S : Stereo, ∃ h : L.Avoids S, S.Positive ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n], ∀ v : C → Fin n → E3,
      (∀ c, NearbyFin ((L.project S h).curve c) (v c)) →
      EmbeddingPath (L.approximation S h v) := by
  obtain ⟨S, hS, h⟩ := L.exists_positive_chart
  exact ⟨S, h, hS, L.eventually_approximation S h⟩

end SphereLink

namespace SphereFraming

variable {L : SphereLink C} (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
  (v w : C → Fin n → E3) (δ : ℝ)

def approximation (u : ℝ) : Bands C δ → S3 :=
  S.toSphere ∘ onBands δ (fun i => deformFin ((L.project S h).curve i) (v i) u)
    (fun i => deformFin ((F.project S h).vector i) (w i) u)

theorem approximation_apply (u : ℝ) (i : C) (s : ℝ) (a : Icc (-δ) δ) :
    (F.approximation S h v w δ u ((i, (s : AddCircle (1 : ℝ))), a) : E4) =
      S.back (ribbon (deformFin ((L.project S h).curve i) (v i) u)
        (deformFin ((F.project S h).vector i) (w i) u) s a) := by
  unfold approximation
  rw [comp_apply, onBands_coe (fun j => periodic_deformFin ((L.project S h).periodic j) (v j) u)
    (fun j => periodic_deformFin ((F.project S h).periodic j) (w j) u)]
  rfl

theorem approximation_zero (i : C) (s : ℝ) (a : Icc (-δ) δ) :
    (F.approximation S h v w δ 0 ((i, (s : AddCircle (1 : ℝ))), a) : E4) = F.band S h i s a := by
  rw [F.approximation_apply, deformFin_zero, deformFin_zero, band]

theorem approximation_core (u : ℝ) (i : C) (s : ℝ) (hd : 0 ≤ δ) :
    F.approximation S h v w δ u ((i, (s : AddCircle (1 : ℝ))),
      ⟨0, neg_nonpos.mpr hd, hd⟩) = L.approximation S h v u (i, (s : AddCircle (1 : ℝ))) := by
  apply Subtype.ext
  rw [F.approximation_apply, L.approximation_apply, ribbon]
  simp only [zero_smul, add_zero]

theorem approximation_one_edge (i : C) (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (a : Icc (-δ) δ) :
    S.forward (F.approximation S h v w δ 1
      ((i, ((((k.val : ℝ) + t) / n : ℝ) : AddCircle (1 : ℝ))), a) : E4) =
      blend (v i k) (v i (k + 1)) t + a.val • blend (w i k) (w i (k + 1)) t := by
  rw [F.approximation_apply, S.forward_back, deformFin_one, deformFin_one, ribbon,
    polygonFin_edge _ k ht, polygonFin_edge _ k ht]

variable [TopologicalSpace C]

theorem endpoint_ribbon (hp : EmbeddingPath (F.approximation S h v w δ)) :
    RibbonEmbedded (fun i => polygonFin (v i)) (fun i => polygonFin (w i)) δ := by
  intro i j s t a b ha hb he
  let a' : Icc (-δ) δ := ⟨a, abs_le.mp ha⟩
  let b' : Icc (-δ) δ := ⟨b, abs_le.mp hb⟩
  have h₁ := (hp.2 1 ⟨zero_le_one, le_rfl⟩).injective
  have heq : ((i, (s : AddCircle (1 : ℝ))), a') = ((j, (t : AddCircle (1 : ℝ))), b') := by
    apply h₁
    apply Subtype.ext
    rw [F.approximation_apply, F.approximation_apply, deformFin_one, deformFin_one,
      deformFin_one, deformFin_one]
    exact congrArg S.back he
  obtain ⟨hij, hab⟩ := Prod.mk.inj heq
  obtain ⟨hi, hst⟩ := Prod.mk.inj hij
  refine ⟨hi, ?_, congrArg Subtype.val hab⟩
  have he₀ : ((s - t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hst, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp he₀
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, by linarith only [hk]⟩

theorem endpoint_transverse (hd : 0 < δ) (hp : EmbeddingPath (F.approximation S h v w δ))
    (i : C) (k : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![v i (k + 1) - v i k, blend (w i k) (w i (k + 1)) t] :=
  polygonFin_transverse (F.endpoint_ribbon S h v w δ hp) hd i k ht

variable [DiscreteTopology C] [Finite C]

theorem exists_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ c, NearbyFin ((L.project S h).curve c) (v c)) →
      (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
      EmbeddingPath (F.approximation S h v w δ) := by
  obtain ⟨δ, hd, hp⟩ := (F.project S h).exists_embeddingPathFin
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hp] with n hn inst v w hv hw
  exact (hn v w hv hw).postcomp S.continuous_toSphere S.injective_toSphere

theorem exists_approximation :
    ∃ S : Stereo, ∃ h : L.Avoids S, S.Positive ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ c, NearbyFin ((L.project S h).curve c) (v c)) →
      (∀ c, NearbyFin ((F.project S h).vector c) (w c)) →
      EmbeddingPath (F.approximation S h v w δ) := by
  obtain ⟨S, hS, h⟩ := L.exists_positive_chart
  exact ⟨S, h, hS, F.exists_radius S h⟩

theorem exists_generic_approximation :
    ∃ S : Stereo, ∃ h : L.Avoids S, S.Positive ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n], ∀ A : Set (C → Fin n → E3), Dense A →
      ∃ v ∈ A, (∀ c, NearbyFin ((L.project S h).curve c) (v c)) ∧
        Embedded (fun i => polygonFin (v i)) ∧
        EmbeddingPath (L.approximation S h v) ∧
        EmbeddingPath (F.approximation S h v
          (fun i => samplesFin ((F.project S h).vector i) n) δ) := by
  obtain ⟨S, h, hS, δ, hd, hp⟩ := F.exists_approximation
  refine ⟨S, h, hS, δ, hd, ?_⟩
  filter_upwards [hp, L.eventually_approximation S h, (L.project S h).eventually_embeddedFin]
    with n hp' hl he inst A hA
  obtain ⟨v, hA', hv⟩ := exists_nearbyFin (L.project S h).curve hA
  refine ⟨v, hA', hv, ?_, hl v hv, hp' v _ hv (fun _ => samplesFin_nearby _ _)⟩
  simpa only [deformFin_one] using he v hv 1 ⟨zero_le_one, le_rfl⟩

end SphereFraming

end LeanK6.Divisibility.LinkApprox
