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

public import LeanK6.ColoredSpheres.RelativeHomology.Corners

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Local conditions on the primitive charts, before integration. The
conditions at the five-point chamber refer only to germ restrictions
to its five sides. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)


open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Pentagon
open scoped unitInterval
variable {L : Type*} [Field L] [Algebra k L] {Ω : Type*}
  (D : Form I (Payload k B 3 →ₗ[k] L) Ω)
  (μ : Integral k J) (positive : Set B)

def word4 (e a b c : B) : Payload k B 3 := e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))

structure Germs : Prop where
  full : Submodule.span k (insert (1:B) positive) = ⊤
  reduced : ∀ x, Form.Compare D D (probe (tensorAct τ 3 μ.e x)) (probe x) standard standard
  units : ∀ e a b c : B, e = 1 ∨ a = 1 ∨ b = 1 ∨ c = 1 →
    Form.ZeroAlong D (probe (word4 (k:=k) e a b c)) standard
  reversal : ∀ x, x ∈ invSpace (tensorAct τ 3) →
    Form.Compare D D (probe x) (probe (peel k B 2 x)) standard standard.symm
  trivial : ∀ e a b c : B, e ∈ invSpace τ → a ∈ invSpace τ → b ∈ invSpace τ → c ∈ invSpace τ →
    Form.ZeroAlong D (probe (word4 (k:=k) e a b c)) standard
  sides : ∀ e a b c d : B, e ∈ positive → a ∈ positive → b ∈ positive →
    c ∈ positive → d ∈ positive →
      Sides D (tensorAct τ 4 μ.e (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))))

theorem Germs.reading (h : Germs τ D μ positive) :
    ReadingL τ μ (Form.read D standard) positive where
  full := h.full
  haar := by
    apply LinearMap.ext
    intro x
    exact (h.reduced x).eq _ _ _ _ _ _
  units := by
    intro a b c
    exact ⟨(h.units 1 a b c (Or.inl rfl)).zero _ _ _,
      (h.units a 1 b c (Or.inr (Or.inl rfl))).zero _ _ _,
      (h.units a b 1 c (Or.inr (Or.inr (Or.inl rfl)))).zero _ _ _,
      (h.units a b c 1 (Or.inr (Or.inr (Or.inr rfl)))).zero _ _ _⟩
  reversal := by
    intro x hx
    have he := (h.reversal x hx).eq _ _ _ _ _ _
    rw [Form.read_reverse] at he
    exact he
  trivial := fun e a b c he ha hb hc =>
    (h.trivial e a b c he ha hb hc).zero _ _ _
  corners := fun e a b c d he ha hb hc hd =>
    (h.sides e a b c d he ha hb hc hd).corners _ _

end LeanK6.PeriodMaps.Unpack

