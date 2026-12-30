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

public import LeanK6.Rigidity.PeriodMaps.IntervalChamber
public import LeanK6.Rigidity.PeriodMaps.IntervalQuotient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 6700
set_option synthInstance.maxHeartbeats 170000

/-! §4.4 at the two peripheral generators.  The tensor action fixes each
of the four faces after multiplication.  The initial two follow from
the terminal calculation by the same pivotal rotation. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module LinearMap TensorProduct
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar LeanK6.GroundField
open Atlas Pentagon Unpack InvariantIntegral
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k B : Type} [Field k] [CharZero k] [Ring B] [Algebra k B]
  {J : Type*} [Ring J] [HopfAlgebra k J] [Module.Finite k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (τ : J →ₐ[k] Module.End k B) (T : Crossing k J)
  (μ : Integral k J) («σ» : J ≃ₐ[k] SplitAlg k d)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (hm : MultActionCompat τ) (ht : τ T.curl = 1)

private theorem rotate_ab (z : Payload k B 3) :
    face k B 2 1 (peel k B 2 z) = peel k B 1 (face k B 2 0 z) := by
  have eq : (face k B 2 1).comp (peel k B 2).toLinearMap =
      (peel k B 1).toLinearMap.comp (face k B 2 0) := by
    apply ext₃
    intro a b c e
    change face k B 2 1 (peel k B 2 (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e)))) =
      peel k B 1 (face k B 2 0 (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e))))
    erw [rot₃_apply, slot₃_1]
  exact LinearMap.congr_fun eq z

private theorem rotate_ce (z : Payload k B 3) :
    lastFace k B 2 (peel k B 2 z) = peel k B 1 (face k B 2 2 z) := by
  have eq : (lastFace k B 2).comp (peel k B 2).toLinearMap =
      (peel k B 1).toLinearMap.comp (face k B 2 2) := by
    apply ext₃
    intro a b c e
    change lastFace k B 2 (peel k B 2 (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e)))) =
      peel k B 1 (face k B 2 2 (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] e))))
    erw [rot₃_apply, wrap₃]
  exact LinearMap.congr_fun eq z

include μ «σ» hs hm ht in
theorem initial_faces (x : Payload k B 3) (hx : x ∈ invSpace (tensorAct τ 3)) :
    face k B 2 1 (second4 τ T x) = face k B 2 1 x ∧
      lastFace k B 2 (second4 τ T x) = lastFace k B 2 x := by
  obtain ⟨z, rfl⟩ := (peel k B 2).surjective x
  have hz := unrotate_inv τ hs μ z hx
  rw [second_rot, rotate_ab, rotate_ab, rotate_ce, rotate_ce,
    first_slot τ T hs hm ht, complement_slot τ «σ» T hs hm ht _ hz]
  exact ⟨rfl, rfl⟩

variable {X : Type} [AddCommGroup X] [Module k X] {G : Type*} [Group G]
  {Ω : Type*} (D : Form I (Dual k (Payload k B 3)) Ω) (r : ℕ) [NeZero r]
  (q : Period k G (Dual k X)) (s : IntervalSlice τ T D r q)

omit [Module.Finite k J] [CharZero k] [NeZero r] in
theorem face_pin (b : Bool) (F : Payload k B 3 →ₗ[k] Payload k B 2)
    (h : ∀ x ∈ invSpace (tensorAct τ 3), F (actAt τ T b x) = F x)
    (φ : Dual k (Payload k B 2)) :
    q.T (peripheral r s.f b) (φ.comp (F.comp s.a)) = φ.comp (F.comp s.a) := by
  rw [s.dual]
  ext x
  change φ (F (s.a (s.ρ ((peripheral r s.f b)⁻¹) x))) = φ (F (s.a x))
  rw [← h _ (s.fixed _), ← s.turns, ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

omit [Module.Finite k J] [CharZero k] [NeZero r] in
theorem quotient_face_pin {o : Dual k X}
    (d : Through (normalPeriod q o) (uncutMap s.a))
    (b : Bool) (F : Payload k B 3 →ₗ[k] Payload k B 2)
    (h : ∀ x ∈ invSpace (tensorAct τ 3), F (actAt τ T b x) = F x)
    (φ : Dual k (Payload k B 2)) :
    d.period.T (peripheral r s.f b) (φ.comp (F.comp (range s.a).subtype)) =
      φ.comp (F.comp (range s.a).subtype) := by
  apply uncutMap_injective s.a
  rw [d.linear]
  exact face_pin τ T D r q s b F h φ

variable (R : Type) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
  (hR : ∀ a : R, algebraMap R B a ∈ invSpace τ)
  (positive : Set B) (g : Germs τ D μ positive)

include «σ» hs hm ht s in
theorem interval_slice :
    Nonempty (Slice (intervalChamber τ μ hs hm R hR positive D g) q) := by
  obtain ⟨o, d, h₀, h₁, marks⟩ := interval_quotient τ T D r q s
  obtain ⟨hgen, hmark⟩ := Four.slice_inputs r d.period s.f s.onto marks
  refine ⟨{
    A := range s.a
    p := d.period
    g₀ := s.f (Four.zero r)
    g₁ := s.f (Four.one r)
    rot := Set.range (s.f ∘ Four.rotation r)
    gen := hgen
    mark := hmark
    i := (range s.a).subtype
    ea := (face k B 2 0).comp (range s.a).subtype
    bc := (face k B 2 2).comp (range s.a).subtype
    ab := (face k B 2 1).comp (range s.a).subtype
    ce := (lastFace k B 2).comp (range s.a).subtype
    faces := by rw [difference]; rfl
    b₀ := h₀
    b₁ := h₁
    inertia₀ := ?_
    inertia₁ := ?_
    j := uncutMap s.a
    offset := o
    transport := d.linear
    class_eq := fun g => by rw [d.reading]; exact (sub_add_cancel (q.b g) (o - q.T g o)).symm }⟩
  · intro φ _
    exact ⟨quotient_face_pin τ T D r q s d false _ (fun x hx =>
      (initial_faces τ T μ «σ» hs hm ht x hx).1) φ,
      quotient_face_pin τ T D r q s d false _ (fun x hx =>
        (initial_faces τ T μ «σ» hs hm ht x hx).2) φ⟩
  · intro φ _
    exact ⟨quotient_face_pin τ T D r q s d true _ (fun x _ => first_slot τ T hs hm ht x) φ,
      quotient_face_pin τ T D r q s d true _ (fun x hx => complement_slot τ «σ» T hs hm ht x hx) φ⟩

end LeanK6.PeriodMaps.Canonical
end
