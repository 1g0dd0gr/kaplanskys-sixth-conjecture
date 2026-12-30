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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# §4.6. Small steps of the straight-line homotopy

A single time grid works for all pairs of endpoints in the compact set.
The open neighborhoods in the domain can depend on the step and the point.
-/

open Set

namespace LeanK6.PeriodMaps.Sphere.Geo.Steps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Lebesgue number on the compact union of segments pulls back to a
uniform time bound by uniform continuity on the compact parameter space. -/
private theorem small_times {Ω C : Set E} {O : E → Set E}
    (hconv : Convex ℝ Ω) (hO : ∀ z ∈ Ω, IsOpen (O z) ∧ z ∈ O z)
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist t s < δ → ∃ z ∈ Ω, AffineMap.lineMap a b s ∈ O z ∧ AffineMap.lineMap a b t ∈ O z := by
  let D : Set ((E × E) × ℝ) := (C ×ˢ C) ×ˢ Icc 0 1
  let H : (E × E) × ℝ → E := fun p => AffineMap.lineMap p.1.1 p.1.2 p.2
  have hD : IsCompact D := (hC.prod hC).prod isCompact_Icc
  have hH : Continuous H := by
    simp only [H, AffineMap.lineMap_apply_module']
    exact (continuous_snd.smul (continuous_fst.snd.sub continuous_fst.fst)).add continuous_fst.fst
  have hcover : H '' D ⊆ ⋃ z : Ω, O z := by
    rintro _ ⟨p, hp, rfl⟩
    have hz : H p ∈ Ω := hconv.lineMap_mem (hCΩ hp.1.1) (hCΩ hp.1.2) hp.2
    exact mem_iUnion.mpr ⟨⟨H p, hz⟩, (hO _ hz).2⟩
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric (c := fun z : Ω => O z)
    (hD.image hH) (fun z => (hO z z.property).1) hcover
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous hH.continuousOn) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb s hs t ht hts
  have hs' : ((a, b), s) ∈ D := ⟨⟨ha, hb⟩, hs⟩
  have ht' : ((a, b), t) ∈ D := ⟨⟨ha, hb⟩, ht⟩
  obtain ⟨z, hz⟩ := hball _ (mem_image_of_mem H hs')
  refine ⟨z, z.property, hz (Metric.mem_ball_self hε), hz (Metric.mem_ball.mpr ?_)⟩
  exact hnear _ ht' _ hs' (by rwa [dist_prod_same_left])

/-- Equal time steps of length strictly less than the chosen bound. -/
private theorem time_grid {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = 1 ∧
      (∀ i ≤ m, t i ∈ Icc (0 : ℝ) 1) ∧ ∀ i, dist (t (i + 1)) (t i) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let m := n + 1
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  refine ⟨m, Nat.succ_pos n, fun i => (i : ℝ) / m, ?_, div_self hm.ne', ?_, ?_⟩
  · simp
  · intro i hi
    exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_le_one hm).mpr (Nat.cast_le.mpr hi)⟩
  · intro i
    rw [Real.dist_eq, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      abs_of_pos (div_pos one_pos hm)]
    simpa only [m, Nat.cast_add, Nat.cast_one] using hn

/-- Subdivide the straight-line homotopy into steps locally carried by a
common member of the prescribed cover. Agreement is preserved on all of
`E` at every index, including indices beyond the final step. -/
theorem subdivide [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {O : E → Set E}
    (hO : ∀ z ∈ Ω, IsOpen (O z) ∧ z ∈ O z)
    {f g : E → E} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    {C : Set E} (hC : IsCompact C) (hCΩ : C ⊆ Ω) (hfC : MapsTo f Ω C) (hgC : MapsTo g Ω C) :
    ∃ m : ℕ, 0 < m ∧ ∃ U : ℕ → E → E, U 0 = f ∧ U m = g ∧
      (∀ x, f x = g x → ∀ i, U i x = f x) ∧
      (∀ i ≤ m, ContinuousOn (U i) Ω ∧ MapsTo (U i) Ω Ω) ∧
      ∀ i < m, ∀ x ∈ Ω, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
        ∃ z ∈ Ω, MapsTo (U i) W (O z) ∧ MapsTo (U (i + 1)) W (O z) := by
  obtain ⟨δ, hδ, hsmall⟩ := small_times hconv hO hC hCΩ
  obtain ⟨m, hm, t, ht₀, ht₁, ht, hstep⟩ := time_grid hδ
  let U : ℕ → E → E := fun i x => AffineMap.lineMap (f x) (g x) (t i)
  have hcont (i : ℕ) : ContinuousOn (U i) Ω := by
    simp only [U, AffineMap.lineMap_apply_module']
    exact (continuousOn_const.smul (hg.sub hf)).add hf
  refine ⟨m, hm, U, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    simp only [U, ht₀, AffineMap.lineMap_apply_zero]
  · funext x
    simp only [U, ht₁, AffineMap.lineMap_apply_one]
  · intro x hx i
    simp only [U, ← hx, AffineMap.lineMap_same_apply]
  · intro i hi
    exact ⟨hcont i, fun _ hx => hconv.lineMap_mem (hCΩ (hfC hx)) (hCΩ (hgC hx)) (ht i hi)⟩
  · intro i hi x hx
    obtain ⟨z, hz, hs, hs'⟩ := hsmall _ (hfC hx) _ (hgC hx)
      _ (ht i hi.le) _ (ht (i + 1) hi) (hstep i)
    have ho := (hO z hz).1
    exact ⟨(Ω ∩ U i ⁻¹' O z) ∩ (Ω ∩ U (i + 1) ⁻¹' O z),
      ((hcont i).isOpen_inter_preimage hΩ ho).inter
        ((hcont (i + 1)).isOpen_inter_preimage hΩ ho),
      ⟨⟨hx, hs⟩, ⟨hx, hs'⟩⟩, z, hz, fun _ hy => hy.1.2, fun _ hy => hy.2.2⟩

end LeanK6.PeriodMaps.Sphere.Geo.Steps
