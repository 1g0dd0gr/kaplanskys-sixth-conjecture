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

public import LeanK6.ColoredSpheres.RelativeHomology.Primitive
public import LeanK6.ColoredSpheres.RelativeHomology.Generate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! From a single chamber, average only on invariant vectors. The central
label case and arguments of degree zero are accounted for separately. -/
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

variable (E : Integral k J) [FiniteDimensional k J] [CharZero k]
variable (hs : Function.Involutive (antipode k (A:=J))) (hm : MultActionCompat τ)

/-- A four-point reading with geometric conditions on normalization, orientation reversal
and edge restrictions. -/
structure Reading (ξ : Dual k (Payload k B 3)) (positive : Set B) : Prop where
  full : Submodule.span k (insert (1:B) positive) = ⊤
  haar : ξ.comp (tensorAct τ 3 E.e) = ξ
  units : UnitSlots ξ
  reversal : Reversed τ ξ
  trivial : ∀ e a b c : B, e ∈ invSpace τ → a ∈ invSpace τ → b ∈ invSpace τ → c ∈ invSpace τ →
    ξ (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = 0
  corners : ∀ e a b c d : B, e ∈ positive → a ∈ positive → b ∈ positive →
    c ∈ positive → d ∈ positive →
      CornerValues ξ (tensorAct τ 4 E.e (e ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d)))))

variable {ξ : Dual k (Payload k B 3)} {positive : Set B}

include hs hm in
theorem Reading.closed (h : Reading τ E ξ positive) : range (b₄ k B) ≤ ker ξ := by
  classical
  rw [range_le_ker_iff,← ker_eq_top,eq_top_iff,← quints_full k _ h.full,Submodule.span_le]
  rintro _ ⟨⟨e,a,b,c,d⟩,rfl⟩
  rw [SetLike.mem_coe, mem_ker, comp_apply]
  change ξ (b₄ k B (e.val ⊗ₜ[k] (a.val ⊗ₜ[k] (b.val ⊗ₜ[k] (c.val ⊗ₜ[k] d.val))))) = 0
  by_cases unit : e.val = 1 ∨ a.val = 1 ∨ b.val = 1 ∨ c.val = 1 ∨ d.val = 1
  · rw [interval_eval]
    exact unit_slots _ h.units (reverse_all τ ξ E hs h.haar h.reversal) _ _ _ _ _ unit
  · push Not at unit
    obtain ⟨he,ha,hb,hc,hd⟩ := unit
    exact averaged_corners τ ξ E hs hm h.haar _
      (h.corners _ _ _ _ _ (e.property.resolve_left he) (a.property.resolve_left ha)
        (b.property.resolve_left hb) (c.property.resolve_left hc) (d.property.resolve_left hd))

include hs hm in
theorem Reading.primitive (h : Reading τ E ξ positive) (R : Type v)
    [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hR : ∀ r : R, algebraMap R B r ∈ invSpace τ)
    (D : Submodule k (Payload k B 3))
    (hh : ∀ z ∈ D, tens k B (differential k B 3) (pack k B 2 z) = 0 →
      Covered k B R (pack k B 2 z)) :
    ∃ φ : Dual k (Payload k B 2), φ.comp (tensorAct τ 2 E.e) = φ ∧
      ∀ x, tensorAct τ 3 E.e x ∈ D → φ (b₃ k B x) = ξ x :=
  period_coboundary τ E hs hm R hR D hh ξ h.haar h.trivial (h.closed τ E hs hm)

end LeanK6.PeriodMaps.Unpack

