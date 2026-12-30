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

public import LeanK6.Moduli.MarkedSpheres.TangentEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Curves

variable {n l : ℕ} (f : Fin m ↪ Fin n) (q : Curves n)

theorem restrict_exists :
    ∃ p : Curves m, p.coords = fun i k j => q.coords (f i) (f k) (f j) := by
  obtain ⟨C⟩ := q
  have closed := (isCompact_range (project_continuous (m:=m) (r:=1))).isClosed
  have L : Tendsto (fun t (i k j : Fin m) =>
      ((normalize (C.markings t ∘ f) i k j : ℂ) : OnePoint ℂ))
      (𝓝[≠] (0 : ℂ)) (𝓝 (fun i k j => C.coord (f i) (f k) (f j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k =>
      tendsto_pi_nhds.mpr fun j => C.limit (f i) (f k) (f j)
  have h : (fun i k j => C.coord (f i) (f k) (f j)) ∈ Set.range (project (m:=m) (r:=1)) := by
    refine closed.mem_of_tendsto L ?_
    filter_upwards [C.eventually_injective] with t ht
    obtain ⟨u,hu⟩ := project_conf 1 _ (ht.comp f.injective)
    exact ⟨u.toStable,hu⟩
  obtain ⟨z,hz⟩ := h
  exact ⟨forget z,(coords_forget z).trans hz⟩

def retain := (restrict_exists f q).choose

theorem retain_coords : (retain f q).coords = fun i k j => q.coords (f i) (f k) (f j) :=
  (restrict_exists f q).choose_spec

theorem retain_continuous : Continuous (retain f) := by
  apply embedding.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,retain_coords]
  exact continuous_pi fun i => continuous_pi fun k => continuous_pi fun j =>
    (continuous_apply _).comp ((continuous_apply _).comp
      ((continuous_apply _).comp embedding.continuous))

theorem retain_comp (g : Fin l ↪ Fin m) :
    retain g (retain f q) = retain (g.trans f) q := by
  apply Curves.injective
  rw [retain_coords,retain_coords,retain_coords]
  rfl

theorem retain_id (p : Curves m) : retain (Function.Embedding.refl _) p = p :=
  Curves.injective (retain_coords _ p)

def permute (σ : Equiv.Perm (Fin m)) : Curves m ≃ₜ Curves m where
  toFun := retain σ.symm.toEmbedding
  invFun := retain σ.toEmbedding
  left_inv x := by
    apply Curves.injective
    rw [retain_coords,retain_coords]
    simp
  right_inv x := by
    apply Curves.injective
    rw [retain_coords,retain_coords]
    simp
  continuous_toFun := retain_continuous _
  continuous_invFun := retain_continuous _

theorem permute_coords (σ : Equiv.Perm (Fin m)) (p : Curves m) :
    (permute σ p).coords = fun i k j => p.coords (σ.symm i) (σ.symm k) (σ.symm j) :=
  retain_coords _ _

end Curves

end LeanK6.Divisibility.Moduli
end
