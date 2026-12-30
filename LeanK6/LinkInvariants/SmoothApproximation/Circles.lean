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

public import LeanK6.LinkInvariants.SmoothApproximation.Framing
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

abbrev Circles (C : Type*) := C × AddCircle (1 : ℝ)

abbrev Bands (C : Type*) (δ : ℝ) := Circles C × Icc (-δ) δ

def EmbeddingPath {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (h : ℝ → D → Y) : Prop :=
  Continuous (uncurry h) ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsClosedEmbedding (h u)

theorem EmbeddingPath.track {D Y : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace Y] [T2Space Y] {h : ℝ → D → Y} (hh : EmbeddingPath h) :
    IsClosedEmbedding (fun p : Icc (0 : ℝ) 1 × D => (p.1, h p.1 p.2)) := by
  have hc : Continuous (fun p : Icc (0 : ℝ) 1 × D => (p.1, h p.1 p.2)) :=
    continuous_fst.prodMk (hh.1.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
  apply hc.isClosedEmbedding
  rintro ⟨u, x⟩ ⟨v, y⟩ he
  obtain ⟨rfl, he'⟩ := Prod.mk.inj he
  exact Prod.ext rfl ((hh.2 u u.2).injective he')

variable {C E : Type*}

def onCircles (f : C → ℝ → E) (p : Circles C) : E :=
  AddCircle.liftIco 1 0 (f p.1) p.2

theorem onCircles_coe {f : C → ℝ → E} (hf : ∀ i, Periodic (f i) 1) (i : C) (s : ℝ) :
    onCircles f (i, (s : AddCircle (1 : ℝ))) = f i s :=
  AddCircle.liftIco_coe_apply_of_periodic (hf i) 0 s

theorem circle_coe_eq {s t : ℝ} (h : ∃ k : ℤ, s = t + k) :
    (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
  obtain ⟨k, rfl⟩ := h
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by rw [zsmul_eq_mul, mul_one]⟩
  rw [AddCircle.coe_add, hk, add_zero]

theorem continuous_onCircles [TopologicalSpace C] [DiscreteTopology C] [TopologicalSpace E]
    {f : C → ℝ → E} (hp : ∀ i, Periodic (f i) 1) (hf : ∀ i, Continuous (f i)) :
    Continuous (onCircles f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨i, s⟩
  have hi : Continuous (AddCircle.liftIco (1 : ℝ) 0 (f i)) :=
    AddCircle.liftIco_zero_continuous (by simpa only [zero_add] using (hp i 0).symm)
      (hf i).continuousOn
  refine (hi.comp continuous_snd).continuousAt.congr_of_eventuallyEq ?_
  have he : ∀ᶠ p : Circles C in 𝓝 (i, s), p.1 = i :=
    (continuous_fst.tendsto (i, s)).eventually (p := fun j => j = i) (by simp [nhds_discrete])
  filter_upwards [he] with p he
  simp only [onCircles, he, comp_apply]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : C → ℝ → E} {δ : ℝ}

def onBands (δ : ℝ) (f g : C → ℝ → E) (p : Bands C δ) : E :=
  onCircles f p.1 + p.2.val • onCircles g p.1

theorem onBands_coe (hf : ∀ i, Periodic (f i) 1) (hg : ∀ i, Periodic (g i) 1)
    (i : C) (s : ℝ) (a : Icc (-δ) δ) :
    onBands δ f g ((i, (s : AddCircle (1 : ℝ))), a) = ribbon (f i) (g i) s a := by
  simp only [onBands, onCircles_coe hf, onCircles_coe hg, ribbon]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Embedded.injective (h : Embedded f) (hp : ∀ i, Periodic (f i) 1) :
    Injective (onCircles f) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  intro he
  rw [onCircles_coe hp, onCircles_coe hp] at he
  obtain ⟨hij, hk⟩ := h i j s t he
  exact Prod.ext hij (circle_coe_eq hk)

theorem RibbonEmbedded.injective (h : RibbonEmbedded f g δ)
    (hp : ∀ i, Periodic (f i) 1) (hq : ∀ i, Periodic (g i) 1) :
    Injective (onBands δ f g) := by
  rintro ⟨⟨i, x⟩, a⟩ ⟨⟨j, y⟩, b⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  intro he
  rw [onBands_coe hp hq, onBands_coe hp hq] at he
  obtain ⟨hij, hk, hab⟩ := h i j s t a b (abs_le.mpr a.2) (abs_le.mpr b.2) he
  exact Prod.ext (Prod.ext hij (circle_coe_eq hk)) (Subtype.ext hab)

variable [TopologicalSpace C] [DiscreteTopology C]

theorem continuous_onBands (δ : ℝ) (hp : ∀ i, Periodic (f i) 1) (hq : ∀ i, Periodic (g i) 1)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    Continuous (onBands δ f g) :=
  ((continuous_onCircles hp hf).comp continuous_fst).add
    ((continuous_subtypeVal.comp continuous_snd).smul
      ((continuous_onCircles hq hg).comp continuous_fst))

theorem continuous_onCircles_deformFin {n : ℕ} [NeZero n] (v : C → Fin n → E)
    (hp : ∀ i, Periodic (f i) 1) (hf : ∀ i, Continuous (f i)) :
    Continuous (uncurry (fun u => onCircles (fun i => deformFin (f i) (v i) u))) := by
  have h₁ := continuous_onCircles hp hf
  have h₂ := continuous_onCircles (fun i => periodic_polygonFin (v i))
    (fun i => continuous_polygonFin (v i))
  exact ((continuous_const.sub continuous_fst).smul (h₁.comp continuous_snd)).add
    (continuous_fst.smul (h₂.comp continuous_snd))

theorem continuous_onBands_deformFin {n : ℕ} [NeZero n] (v w : C → Fin n → E)
    (δ : ℝ) (hp : ∀ i, Periodic (f i) 1) (hq : ∀ i, Periodic (g i) 1)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    Continuous (uncurry (fun u => onBands δ (fun i => deformFin (f i) (v i) u)
      (fun i => deformFin (g i) (w i) u))) := by
  have h₁ := continuous_onCircles_deformFin v hp hf
  have h₂ := continuous_onCircles_deformFin w hq hg
  have hc : Continuous (fun p : ℝ × Bands C δ => (p.1, p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  exact (h₁.comp hc).add ((continuous_subtypeVal.comp continuous_snd.snd).smul (h₂.comp hc))

variable [Finite C]

theorem C1Link.eventually_embeddingPathFin (L : C1Link C E) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v : C → Fin n → E,
      (∀ c, NearbyFin (L.curve c) (v c)) →
      EmbeddingPath (fun u => onCircles (fun i => deformFin (L.curve i) (v i) u)) := by
  filter_upwards [L.eventually_embeddedFin] with n hn inst v hv
  have hc := continuous_onCircles_deformFin v L.periodic (fun i => (L.smooth i).continuous)
  refine ⟨hc, fun u hu => ?_⟩
  exact (hc.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    ((hn v hv u hu).injective fun i => periodic_deformFin (L.periodic i) _ _)

theorem Framing.exists_embeddingPathFin {L : C1Link C E} (F : Framing L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E,
      (∀ c, NearbyFin (L.curve c) (v c)) → (∀ c, NearbyFin (F.vector c) (w c)) →
      EmbeddingPath (fun u => onBands δ (fun i => deformFin (L.curve i) (v i) u)
        (fun i => deformFin (F.vector i) (w i) u)) := by
  obtain ⟨δ, hd, h⟩ := F.exists_radiusFin
  refine ⟨δ, hd, ?_⟩
  filter_upwards [h] with n hn inst v w hv hw
  have hc := continuous_onBands_deformFin v w δ L.periodic F.periodic
    (fun i => (L.smooth i).continuous) (fun i => (F.smooth i).continuous)
  refine ⟨hc, fun u hu => ?_⟩
  exact (hc.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    ((hn v w hv hw u hu).injective (fun i => periodic_deformFin (L.periodic i) _ _)
      (fun i => periodic_deformFin (F.periodic i) _ _))

end LeanK6.Divisibility.LinkApprox
