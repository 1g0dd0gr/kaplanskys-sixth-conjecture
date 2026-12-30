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

public import LeanK6.LinkInvariants.ProjectionChange.Compare
public import LeanK6.LinkInvariants.SphericalLinks.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open SphericalLinks

variable {S : Stereo} [TopologicalSpace I]
    {L : I → SphereLink C} {F : ∀ i, SphereFraming (L i)}

def Varies (F : ∀ i, SphereFraming (L i)) : Prop :=
  ∀ c, Continuous (fun p : I × ℝ => smoothPair (F p.1) c p.2)

theorem Varies.pull [TopologicalSpace J] (h : Varies F) {U : J → I} (u : Continuous U) :
    Varies (L:=L ∘ U) (fun j => F (U j)) := fun c =>
  (h c).comp ((u.comp continuous_fst).prodMk continuous_snd)

theorem Varies.fixed (h : Varies F) (p : ∀ i, (L i).Avoids S) :
    Family (fun i => ((L i).project S (p i)).curve)
      (fun i => ((F i).project S (p i)).vector) := by
  have f (c : C) : Continuous (fun y : I × ℝ => (L y.1).curve c y.2) := (h c).fst
  have g (c : C) : Continuous (fun y : I × ℝ => S.push ((L y.1).curve c y.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (S.smooth_push (m:=1) ((L y.1).unit c y.2) (p y.1 c y.2)).continuousAt.tendsto.comp
      ((f c).tendsto y)
  refine Family.of_deriv (fun i => ((L i).project S (p i)).periodic)
    (fun i => ((F i).project S (p i)).periodic)
    (fun i => ((L i).project S (p i)).embedded)
    (fun c => ?_) (fun c => (g c).clm_apply (h c).snd.snd)
    (fun i c => (((L i).project S (p i)).smooth c).differentiable one_ne_zero)
    (fun c => ?_) (fun i => ((F i).project S (p i)).transverse)
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact (S.hasFDerivAt_forward ((L y.1).unit c y.2) (p y.1 c y.2)).continuousAt.tendsto.comp
      ((f c).tendsto y)
  simp only [SphereLink.project_deriv]
  exact (g c).clm_apply (h c).snd.fst

variable [Finite C]

theorem Varies.avoids (h : Varies F) {i : I} (p : (L i).Avoids S) :
    ∀ᶠ j in 𝓝 i, (L j).Avoids S := by
  refine eventually_all.mpr fun c => ?_
  let P (j : I) (t : ℝ) := (L j).curve c t ≠ S.pole
  have u : ∀ᶠ j in 𝓝 i, ∀ t ∈ Icc (0:ℝ) 1, P j t := by
    apply compact_uniform isCompact_Icc
    intro t _
    rw [← nhds_prod_eq]
    exact (h c).fst.continuousAt.eventually_ne (p c t)
  filter_upwards [u] with j r t
  have e := r (Int.fract t) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  unfold P at e
  rwa [periodic_fract ((L j).periodic c)] at e

theorem Varies.locally (h : Varies F) (i : I) (col : C → D) :
    ∀ᶠ j in 𝓝 i, ∀ d, Computes (F i) col d ↔ Computes (F j) col d := by
  obtain ⟨S,s,p⟩ := (L i).exists_positive_chart
  let U := {j | (L j).Avoids S}
  let y : U := ⟨i,p⟩
  let P (j : I) := ∀ d, Computes (F i) col d ↔ Computes (F j) col d
  have u := h.pull (continuous_subtypeVal (p:=fun j => (L j).Avoids S))
  have v : ∀ᶠ j : U in 𝓝 y, P j := by
    filter_upwards [(u.fixed (S:=S) (fun j => j.property)).locally y col] with j r d
    exact (computes_iff s p).trans ((r d).trans (computes_iff s j.property).symm)
  have m := (eventually_nhds_subtype_iff U y P).mp v
  rwa [nhdsWithin_eq_nhds.mpr (show U ∈ 𝓝 (y:I) from h.avoids p)] at m

theorem Varies.iff [PreconnectedSpace I] (h : Varies F) (i j : I) (col : C → D) :
    ∀ d, Computes (F i) col d ↔ Computes (F j) col d :=
  isPreconnected_univ.induction₂
    (fun i j => ∀ d, Computes (F i) col d ↔ Computes (F j) col d)
    (fun i _ => (h.locally i col).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ u v d => (u d).trans (v d))
    (fun _ _ _ _ u d => (u d).symm) (mem_univ i) (mem_univ j)

end LeanK6.Divisibility.StereoChange
end

