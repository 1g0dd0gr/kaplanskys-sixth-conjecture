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

public import LeanK6.ColoredSpheres.RelativeHomology.BundleSpan
public import LeanK6.Rigidity.PeriodMaps.DegreeSlice
public import LeanK6.ColoredSpheres.RelativeHomology.Domain

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Exact test families for the three local comparisons: the four
blocks, the independent trivial inputs, and the five blocks. The
tests involve only disk morphisms of the stated total content. -/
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
variable [Fintype I] [CharZero k] (α : I → ℕ)
local notation "χ" => diskAct C T
local notation "F₄" => bundles C T
local notation "F₅" => chamber C T
local notation "A₄" => multiAction C T 3
local notation "A₅" => multiAction C T 4
local notation "π₀" => single C T
local notation "act₀" => fun p => Label.act (wordOf C p)
variable (μ : Integral k J)

include μ in
theorem test_four (D : Submodule k (Payload k B 3))
    (h : ∀ i, hits C T 3 α i → ∀ y : invSpace ((A₄).src i), (F₄).q i y.val ∈ D)
    {x : Payload k B 3} (hx : onFour C T α x) : x ∈ D :=
  projected_inv C T 3 α μ D h hx.1 hx.2.1 hx.2.2

include μ in
theorem test_five (D : Submodule k (Payload k B 4))
    (h : ∀ i, hits C T 4 α i → ∀ y : invSpace ((A₅).src i), (F₅).q i y.val ∈ D)
    {x : Payload k B 4} (hx : onFive C T α x) : x ∈ D :=
  projected_inv C T 4 α μ D h hx.1 hx.2.1 hx.2.2

theorem trivial_fixed {x : Payload k B 3} (hx : x ∈ unitLabels C T) :
    cut4 (χ μ.e) x = x := by
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,hx]
  | mem x hx =>
    obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := hx
    rw [cut4_word,ha μ.e,hb μ.e,hc μ.e,hd μ.e,μ.eps,
      one_smul,one_smul,one_smul,one_smul]

include μ in
theorem test_trivial (D : Submodule k (Payload k B 3))
    (h : ∀ e a b c : List I, hits C T 3 α (e,a,b,c) →
      ∀ (u : invSpace (act₀ e)) (v : invSpace (act₀ a))
        (w : invSpace (act₀ b)) (z : invSpace (act₀ c)),
        word4 (π₀ e u.val) (π₀ a v.val) (π₀ b w.val) (π₀ c z.val) ∈ D)
    {x : Payload k B 3} (hx : onTrivial C T α x) : x ∈ D := by
  refine projected C T 3 α (cut4 (χ μ.e)) D ?_ (trivial_fixed C T μ hx.1) hx.2.1 hx.2.2
  rintro ⟨e,a,b,c⟩ hi y
  refine cast4_mem (π₀ e) (π₀ a) (π₀ b) (π₀ c) (D.comap (cut4 (χ μ.e))) ?_ y
  intro u v w z
  change cut4 (χ μ.e) (word4 (π₀ e u) (π₀ a v) (π₀ b w) (π₀ c z)) ∈ D
  rw [cut4_word,diskAct_single,diskAct_single,diskAct_single,diskAct_single]
  exact h e a b c hi (P μ _ u) (P μ _ v) (P μ _ w) (P μ _ z)

end LeanK6.PeriodMaps.Family

