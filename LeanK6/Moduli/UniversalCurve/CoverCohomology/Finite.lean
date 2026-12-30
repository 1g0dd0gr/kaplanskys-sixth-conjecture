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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Shifts
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]

open Polynomial

variable [Algebra R[X] U] [IsScalarTower R R[X] U]
  {Q : Type} [AddCommGroup Q] [Module R Q]
  (l : U →ₐ[R] W) (y : W) (d : W →ₗ[R] Q) (J : Submodule R Q)

theorem shifts_span (hinv : l (algebraMap R[X] U X) * y = 1)
    (hl : ∀ u, d (l u) = 0) {a : Set U}
    (hs : Submodule.span R[X] a = ⊤) (ha : ∀ u ∈ a, shifts l y d J u) :
    ∀ u, shifts l y d J u := by
  intro u
  have hu : u ∈ Submodule.span R[X] a := by rw [hs]; exact Submodule.mem_top
  exact Submodule.span_induction (p := fun x _ => shifts l y d J x) ha
    (by intro b; simp)
    (fun _ _ _ _ => shifts_add l y d J)
    (fun p _ _ h => shifts_polynomial l y d J hinv hl h p) hu

theorem finite_of_windows [Module.Finite R[X] U] (r : V →ₐ[R] W) (t : V)
    (hinv : l (algebraMap R[X] U X) * r t = 1)
    (hl : ∀ u, d (l u) = 0) (hr : ∀ v, d (r v) = 0)
    (hL : ∀ w, ∃ (n : ℕ) (u : U), w * l (algebraMap R[X] U X) ^ n = l u)
    (hR : ∀ u, ∃ (m : ℕ) (v : V), l u * r t ^ m = r v)
    (hd : Function.Surjective d) : Module.Finite R Q := by
  obtain ⟨a, g, hg⟩ := Module.Finite.exists_fin (R := R[X]) (M := U)
  choose m v hv using fun i => hR (g i)
  let f : (Σ i : Fin a, Fin (m i)) → Q := fun p => d (l (g p.1) * r t ^ p.2.val)
  let N := Submodule.span R (Set.range f)
  have h : ∀ u, shifts l (r t) d N u := by
    apply shifts_span l (r t) d N hinv hl hg
    rintro _ ⟨i, rfl⟩ b
    by_cases hb : b < m i
    · exact Submodule.subset_span ⟨⟨i, b, hb⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hb)
    rw [pow_add, ← mul_assoc, hv, ← map_pow r, ← map_mul r, hr]
    exact N.zero_mem
  have hN : N = ⊤ := by
    apply top_unique
    rintro q _
    obtain ⟨w, rfl⟩ := hd q
    obtain ⟨b, u, e⟩ := hL w
    have h' := h u b
    rwa [← e, mul_assoc, ← mul_pow, hinv, one_pow, mul_one] at h'
  apply Module.finite_def.mpr
  rw [← hN]
  exact Submodule.fg_span (Set.finite_range f)

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
