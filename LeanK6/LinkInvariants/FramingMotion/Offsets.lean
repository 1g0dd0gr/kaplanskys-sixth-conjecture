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

public import LeanK6.LinkInvariants.FramingMotion.Relative
public import LeanK6.LinkInvariants.Embeddings.Polygon

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Function Filter Topology
open LeanK6.Divisibility.Regularization (Compatible curve)

variable {C : Type*} {n : ℕ} [NeZero n] {V W U B : C → Fin n → E3}

def localOffsets (K : C → ℤ) (V U : C → Fin n → E3) (i : Vertex C n) : ℤ :=
  offsets n K i - relativeCharge (cycle C n) (yCoord V) (zCoord V) (xCoord U) (yCoord U) i

theorem offsets_sum (K : C → ℤ) (c : C) :
    ∑ k : Fin n, offsets n K (c,k) = K c := by
  rw [Finset.sum_eq_single (0 : Fin n)]
  · exact offsets_first K c
  · exact fun _ _ h => offsets_other K c h
  · simp

theorem localOffsets_sum_iff (K : C → ℤ) (c : C) :
    ∑ k, localOffsets K V U (c,k) = correction (roundedDirection (U c)) (roundedField (B c)) ↔
    K c = localCorrection V U B c := by
  unfold localOffsets localCorrection
  rw [Finset.sum_sub_distrib,offsets_sum,sub_eq_iff_eq_add]

theorem component_number {c : C} (hf : NoFlat (V c))
    (ht : ∀ t, LinearIndependent ℝ ![roundedDirection (V c) t,roundedField (W c) t]) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m : ℤ, ∀ U B : C → Fin n → E3,
      dist (U c) (V c) < δ → dist (B c) (W c) < δ →
      ProjectedRegular (U c) → m = localCorrection V U B c := by
  obtain ⟨δ,hδ,h⟩ := localCorrection_constant hf ht
  refine ⟨δ,hδ,?_⟩
  by_cases he : ∃ A : C → Fin n → E3, dist (A c) (V c) < δ ∧ ProjectedRegular (A c)
  · obtain ⟨A,ha,hr⟩ := he
    exact ⟨localCorrection V A W c,fun U B hu hb hs =>
      h _ _ _ _ ha (by simpa using hδ) hu hb hr hs⟩
  · exact ⟨0,fun U _ hu _ hs => (he ⟨U,hu,hs⟩).elim⟩

theorem local_offsets [Finite C] (hf : ∀ c, NoFlat (V c))
    (ht : ∀ c t, LinearIndependent ℝ ![roundedDirection (V c) t,roundedField (W c) t]) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : C → ℤ, ∀ U B : C → Fin n → E3,
      (∀ c k, dist (U c k) (V c k) < δ) → (∀ c k, dist (B c k) (W c k) < δ) →
      ∀ c, ProjectedRegular (U c) →
        ∑ k, localOffsets K V U (c,k) = correction (roundedDirection (U c)) (roundedField (B c)) := by
  choose ε hp hm using fun c => component_number (hf c) (ht c)
  choose K hK using hm
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, δ < ε c :=
    eventually_all.mpr fun c => (eventually_lt_nhds (hp c)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hs⟩ := (hpos.and hd).exists
  refine ⟨δ,hδ,K,fun U B hu hb c hr => (localOffsets_sum_iff K c).mpr ?_⟩
  exact hK c U B (((dist_pi_lt_iff hδ).mpr (hu c)).trans (hs c))
    (((dist_pi_lt_iff hδ).mpr (hb c)).trans (hs c)) hr

theorem local_offsets_smooth [Finite C] (hf : ∀ c, NoFlat (V c))
    (ht : ∀ c t, LinearIndependent ℝ ![roundedDirection (V c) t,roundedField (W c) t]) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : C → ℤ, ∀ U B : C → Fin n → E3,
      (∀ c k, dist (U c k) (V c k) < δ) → (∀ c k, dist (B c k) (W c k) < δ) →
      ∀ c ε, Compatible (U c) (B c) ε →
        ∑ k, localOffsets K V U (c,k) = correction (deriv (curve (U c) ε)) (curve (B c) ε) := by
  obtain ⟨δ,hδ,K,hK⟩ := local_offsets hf ht
  exact ⟨δ,hδ,K,fun U B hu hb c _ he => (hK U B hu hb c he.regular).trans he.correction_eq.symm⟩

end LeanK6.Divisibility.FramingMotion
