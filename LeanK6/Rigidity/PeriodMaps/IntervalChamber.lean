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

public import LeanK6.ColoredSpheres.RelativeHomology.Germs
public import LeanK6.Rigidity.PeriodMaps.OrderedChamber

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6600
set_option synthInstance.maxHeartbeats 165000

/-! §§4.3–4.4. Construct a chamber from local primitives on the interval
and the five edge restrictions on the real pentagon.  Haar averaging
supplies the comparisons on arbitrary tensors. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module LinearMap TensorProduct
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.ColoredSpheres.Bar Atlas Pentagon Unpack InvariantIntegral
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k B : Type} [Field k] [CharZero k] [Ring B] [Algebra k B]
  {J : Type*} [Ring J] [HopfAlgebra k J] [Module.Finite k J]
  (τ : J →ₐ[k] Module.End k B)
  (μ : Integral k J) (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (hm : MultActionCompat τ)
  (R : Type) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
  (hR : ∀ r : R, algebraMap R B r ∈ invSpace τ)
  (ξ : Dual k (Payload k B 3)) (positive : Set B)
  (h : Reading τ μ ξ positive)

def unitTensors : Submodule k (Payload k B 3) :=
  Submodule.span k {x | ∃ e a b c : B, e ∈ invSpace τ ∧ a ∈ invSpace τ ∧
    b ∈ invSpace τ ∧ c ∈ invSpace τ ∧ x = e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))}

include hR in
theorem average_units :
    centralTensors k B R ≤ (unitTensors τ).comap (tensorAct τ 3 μ.e) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e, a, b, c, rfl⟩
  apply Submodule.subset_span
  exact ⟨_, _, _, _, average_mem μ τ e, hR a, hR b, hR c,
    central_average τ μ _ _ _ _ (hR a) (hR b) (hR c)⟩

include h in
theorem units_zero : unitTensors τ ≤ ker ξ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e, a, b, c, he, ha, hb, hc, rfl⟩
  exact h.trivial e a b c he ha hb hc

include hs hm h in
theorem primitive_corners (e a b c d : B)
    (he : e ∈ positive) (ha : a ∈ positive) (hb : b ∈ positive)
    (hc : c ∈ positive) (hd : d ∈ positive) :
    ∃ x y z t u : k, interval ξ (e * a) b c d = t-z ∧
      interval ξ e (a * b) c d = u-x ∧ interval ξ e a (b * c) d = z-y ∧
      interval ξ e a b (c * d) = t-u ∧ interval ξ (d * e) a b c = y-x := by
  let v := e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))
  have cor : CornerValues ξ (tensorAct τ 4 μ.e v) := h.corners e a b c d he ha hb hc hd
  unfold CornerValues at cor
  have face₀ (i : ℕ) :
      ξ (face k B 3 i (tensorAct τ 4 μ.e v)) = ξ (face k B 3 i v) := by
    erw [face_equiv τ hm 3 i μ.e v, average_reading τ ξ μ h.haar]
  have wrap : ξ (lastFace k B 3 (tensorAct τ 4 μ.e v)) = ξ (lastFace k B 3 v) := by
    erw [last_average τ μ hs hm 3 v, average_reading τ ξ μ h.haar]
  rw [face₀, face₀, face₀, face₀, wrap] at cor
  unfold v at cor
  erw [slot₄_0, slot₄_1, slot₄_2, slot₄_3, wrap₄] at cor
  exact cor

def readingChamber : Chamber (b₃ k B) (b₄ k B) (centralTensors k B R) where
  ξ := ξ
  H₂ := tensorAct τ 2 μ.e
  H₃ := tensorAct τ 3 μ.e
  proj := average_idem μ _
  inv := h.haar
  compat := average₃ τ μ hs hm
  U := unitTensors τ
  haar _ hx := average_units τ μ R hR hx
  trivial := units_zero τ μ ξ positive h
  Z := let P := insert (1 : B) positive; ↥P × ↥P × ↥P × ↥P × ↥P
  R := B
  v := quints k (insert (1 : B) positive)
  gen := quints_full k _ h.full
  slots z := (z.1.val, z.2.1.val, z.2.2.1.val, z.2.2.2.1.val, z.2.2.2.2.val)
  f := interval ξ
  evaluate := by rintro ⟨e, a, b, c, d⟩; exact interval_eval ξ _ _ _ _ _
  norm := h.units
  reverse := by
    intro a b c d
    refine ⟨0, interval ξ a b c d, (sub_zero _).symm, ?_⟩
    rw [zero_sub, reverse_all τ ξ μ hs h.haar h.reversal a b c d, neg_neg]
  corner := by
    rintro ⟨e, a, b, c, d⟩
    by_cases unit : e.val = 1 ∨ a.val = 1 ∨ b.val = 1 ∨ c.val = 1 ∨ d.val = 1
    · exact Or.inl unit
    push Not at unit
    obtain ⟨he, ha, hb, hc, hd⟩ := unit
    exact Or.inr (primitive_corners τ μ hs hm ξ positive h _ _ _ _ _
      (e.property.resolve_left he) (a.property.resolve_left ha) (b.property.resolve_left hb)
      (c.property.resolve_left hc) (d.property.resolve_left hd))

variable {Ω : Type*}
  (D : Form I (Dual k (Payload k B 3)) Ω)
  (g : Germs τ D μ positive)

def intervalChamber : Chamber (b₃ k B) (b₄ k B) (centralTensors k B R) :=
  readingChamber τ μ hs hm R hR (Form.read D standard) positive
    (by simpa only [LinearMap.id_comp] using
      ReadingL.lower τ μ (Form.read D standard) positive LinearMap.id (g.reading τ D μ positive))

end LeanK6.PeriodMaps.Canonical
end
