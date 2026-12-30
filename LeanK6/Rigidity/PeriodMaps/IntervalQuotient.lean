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

public import LeanK6.Rigidity.PeriodMaps.Endpoint
public import LeanK6.Rigidity.PeriodMaps.QuotientPeriod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 170000

/-! The quotient block in the chamber. Its coefficient space is the
image of the uncut invariant space under the simultaneous disk map.
The raw marking rotations may be nontrivial. Their action is trivial
on the quotient, which is where the peripheral calculation takes place. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module LinearMap
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.ColoredSpheres.Bar Atlas Pentagon Unpack
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
  {J : Type*} [Ring J] [HopfAlgebra k J]
  {X : Type} [AddCommGroup X] [Module k X] {G : Type*} [Group G]
  {Ω : Type*} (τ : J →ₐ[k] Module.End k B) (T : Crossing k J)
  (D : Form I (Dual k (Payload k B 3)) Ω) (r : ℕ)
  (q : Period k G (Dual k X)) (s : IntervalSlice τ T D r q)

def fourSet (f : Four.Framed r →* G) : Set G :=
  insert (f (Four.zero r)) (insert (f (Four.one r)) (Set.range (f ∘ Four.rotation r)))

theorem fourSet_generates [NeZero r] : Subgroup.closure (fourSet r s.f) = ⊤ := by
  rw [fourSet, Set.range_comp, ← Set.image_insert_eq, ← Set.image_insert_eq,
      ← MonoidHom.map_closure, Four.generate, ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr s.onto

theorem fourSet_order : ∀ g ∈ fourSet r s.f, g ^ r = 1 := by
  obtain ⟨h₀, h₁, _⟩ := Four.peripheral_powers r 1
  rintro g (rfl | rfl | ⟨i, rfl⟩)
  · rw [← map_pow, h₀, map_one]
  · rw [← map_pow, h₁, map_one]
  · change s.f (Four.rotation r i) ^ r = 1
    rw [← map_pow, Four.rotation_power, map_one]

theorem interval_stable (g : G) (hg : g ∈ fourSet r s.f)
    (φ : Dual k (range s.a)) :
    q.T g⁻¹ (uncutMap s.a φ) ∈ range (uncutMap s.a) := by
  obtain ⟨ψ, rfl⟩ := uncutMap_ext s.a φ
  have he : q.T g⁻¹ (uncutMap s.a (ψ.comp (range s.a).subtype)) =
      (ψ.comp s.a).comp (s.ρ g) := by
    rw [s.dual, uncutMap_full]
    apply LinearMap.ext
    intro x
    change ψ (s.a (s.ρ (g⁻¹)⁻¹ x)) = ψ (s.a (s.ρ g x))
    rw [inv_inv]
  rw [he]
  have hf (b : Bool) : (ψ.comp s.a).comp (s.ρ (peripheral r s.f b)) ∈ range (uncutMap s.a) := by
    refine ⟨(ψ.comp (actAt τ T b)).comp (range s.a).subtype, ?_⟩
    apply LinearMap.ext
    intro x
    exact congrArg ψ (s.turns b x).symm
  rcases hg with rfl | rfl | ⟨i, rfl⟩
  · exact hf false
  · exact hf true
  · refine ⟨ψ.comp (range s.a).subtype, ?_⟩
    apply LinearMap.ext
    intro x
    exact congrArg ψ (s.mark i x).symm

theorem interval_quotient [NeZero r] :
    ∃ (o : Dual k X) (d : Through (normalPeriod q o) (uncutMap s.a)),
      d.period.b (s.f (Four.zero r)) = 0 ∧
      d.period.b (s.f (Four.one r)) =
        (Form.read D standard).comp (range s.a).subtype -
        d.period.T (s.f (Four.one r)) ((Form.read D standard).comp (range s.a).subtype) ∧
      ∀ i, d.period.T (s.f (Four.rotation r i)) = 1 := by
  obtain ⟨o, h₀, h₁, hm⟩ := interval_normal τ T D r q s
  have hs : ∀ g ∈ fourSet r s.f, ∃ x : Dual k (range s.a),
      (normalPeriod q o).b g = uncutMap s.a x - q.T g (uncutMap s.a x) := by
    rintro g (rfl | rfl | ⟨i, rfl⟩)
    · exact ⟨0, by rw [h₀, map_zero, map_zero, sub_self]⟩
    · exact ⟨(Form.read D standard).comp (range s.a).subtype, h₁⟩
    · exact ⟨0, by rw [Function.comp_apply, hm i, map_zero, map_zero, sub_self]⟩
  obtain ⟨d⟩ := through_generators (normalPeriod q o) (uncutMap s.a) (fourSet r s.f)
    (fourSet_generates τ T D r q s) (fourSet_order τ T D r q s)
    (uncutMap_injective s.a) (interval_stable τ T D r q s) hs
  refine ⟨o, d, ?_, ?_, ?_⟩
  · apply uncutMap_injective s.a
    rw [d.reading, h₀, map_zero]
  · apply uncutMap_injective s.a
    rw [d.reading, h₁, map_sub, d.linear, uncutMap_full]
    rfl
  · intro i
    apply LinearMap.ext
    intro x
    apply uncutMap_injective s.a
    rw [one_apply_eq_self, d.linear]
    let g := s.f (Four.rotation r i)
    change q.T g (uncutMap s.a x) = uncutMap s.a x
    rw [s.dual]
    apply LinearMap.ext
    intro v
    have ha := s.mark i (s.ρ g⁻¹ v)
    change s.a (s.ρ g (s.ρ g⁻¹ v)) = _ at ha
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at ha
    change x (s.a.rangeRestrict (s.ρ g⁻¹ v)) = x (s.a.rangeRestrict v)
    exact congrArg x (Subtype.ext ha.symm)

end LeanK6.PeriodMaps.Canonical
