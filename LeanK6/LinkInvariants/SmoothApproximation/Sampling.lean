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

public import LeanK6.LinkInvariants.SmoothApproximation.Vertices

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

variable {C E : Type*} {n : ℕ}

def samplesFin (f : ℝ → E) (n : ℕ) (k : Fin n) : E := f (grid n k.val)

theorem repeat_samplesFin [NeZero n] {f : ℝ → E} (hf : Periodic f 1) :
    repeatVertices (samplesFin f n) = samples f n :=
  funext (periodic_vertexIndex (periodic_samples hf n))

variable [NormedAddCommGroup E]

theorem samplesFin_nearby (f : ℝ → E) (n : ℕ) : NearbyFin f (samplesFin f n) := by
  intro k
  rw [samplesFin, sub_self, norm_zero]
  exact sq_nonneg _

theorem nearbyFin_nhds [Finite C] [NeZero n] (f : C → ℝ → E) :
    ∀ᶠ v : C → Fin n → E in 𝓝 (fun c => samplesFin (f c) n),
      ∀ i, NearbyFin (f i) (v i) := by
  refine eventually_all.mpr fun i => ?_
  unfold NearbyFin
  refine eventually_all.mpr fun k => ?_
  have hc : Continuous (fun v : C → Fin n → E => ‖v i k - f i (grid n k.val)‖) :=
    by fun_prop
  have hh := hc.tendsto (fun c => samplesFin (f c) n)
  simp only [samplesFin, sub_self, norm_zero] at hh
  have hn : 0 < n := NeZero.pos n
  exact (hh.eventually_lt_const (show (0 : ℝ) < (1 / (n : ℝ)) ^ 2 by positivity)).mono
    fun _ h => h.le

theorem exists_nearbyFin [Finite C] [NeZero n] (f : C → ℝ → E)
    {A : Set (C → Fin n → E)} (hA : Dense A) :
    ∃ v ∈ A, ∀ i, NearbyFin (f i) (v i) :=
  ((mem_closure_iff_frequently.mp (hA _)).and_eventually (nearbyFin_nhds f)).exists

variable [NormedSpace ℝ E] [NeZero n] {f : ℝ → E}

theorem polygonFin_samples (hf : Periodic f 1) : polygonFin (samplesFin f n) = secant f n := by
  rw [polygonFin, repeat_samplesFin hf, secant]

theorem deformFin_samples (hf : Periodic f 1) : deformFin f (samplesFin f n) = deform f n := by
  rw [deformFin, repeat_samplesFin hf, deform]

end LeanK6.Divisibility.LinkApprox
