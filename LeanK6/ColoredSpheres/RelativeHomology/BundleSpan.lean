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

public import LeanK6.ColoredSpheres.RelativeHomology.Bundle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
After projection it suffices to test one multidegree on nonempty blocks. Each leaf may
be Haar-averaged before applying the disk map.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Family
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
variable {J : Type v} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "V₀" => fun p => Label.X (wordOf C p)
local notation "B" => DiskAlg C T
open FourFaces Selection Unpack
local notation "Pₘ" => pieces C T
local notation "F₊" => nonemptyPart C T
open LeanK6.TraceBounds.AntipodeTrace
variable [Fintype I] [CharZero k] (m : ℕ) (α : I → ℕ)
local notation "Wₘ" => (pieces C T m)
local notation "Aₘ" => multiAction C T m
local notation "qₘ" => Selection.take (colorsAt C T m) α
local notation "Fₘ" => allSlots C T F₊ m

theorem projected (f : Module.End k (Wₘ).total) (D : Submodule k (Wₘ).total)
    (h : ∀ i, hits C T m α i → ∀ y, f ((Wₘ).q i y) ∈ D)
    {x : (Wₘ).total} (hf : f x = x) (hp : Fₘ x = x) (ht : x ∈ fiber (colorsAt C T m) α) :
    x ∈ D := by
  classical
  let op : Module.End k (Wₘ).total := f.comp ((qₘ).comp Fₘ)
  have he : D.comap op = ⊤ := by
    apply Descends.span (pieces_descend C T m)
    intro i y
    change f (qₘ (Fₘ ((Wₘ).q i y))) ∈ D
    rw [cut_on]
    by_cases ha : alive C T m i
    · rw [ite_eq_left ha]
      by_cases hh : α = tally (rows C T m i)
      · rw [Selection.take_eq _ _ _ (hh.symm ▸ color_on C T m i y)]
        exact h i ⟨ha,hh.symm⟩ y
      · rw [Selection.take_ne _ _ _ hh (color_on C T m i y),map_zero]
        exact D.zero_mem
    · rw [ite_eq_right ha,map_zero,map_zero]
      exact D.zero_mem
  have hx : x ∈ D.comap op := by rw [he]; exact trivial
  change f (qₘ (Fₘ x)) ∈ D at hx
  rwa [hp,Selection.take_eq _ _ x ht,hf] at hx

variable (μ : Integral k J)

include μ in
theorem projected_inv (D : Submodule k (Wₘ).total)
    (h : ∀ i, hits C T m α i → ∀ y : invSpace ((Aₘ).src i), (Wₘ).q i y.val ∈ D)
    {x : (Wₘ).total} (hx : x ∈ invSpace (Aₘ).dst) (hp : Fₘ x = x)
    (ht : x ∈ fiber (colorsAt C T m) α) :
    x ∈ D := by
  apply projected C T m α ((Aₘ).dst μ.e) D _ _ hp ht
  · intro i hi y
    rw [← (Aₘ).q i μ.e y]
    exact h i hi (P μ ((Aₘ).src i) y)
  · rw [hx μ.e,μ.eps,one_smul]

end LeanK6.PeriodMaps.Family

