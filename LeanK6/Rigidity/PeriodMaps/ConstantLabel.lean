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

public import LeanK6.ColoredSpheres.RelativeHomology.FamilyForm
public import LeanK6.ColoredSpheres.RelativeHomology.Germs
public import LeanK6.Rigidity.PeriodMaps.Canonical
public import LeanK6.Rigidity.PeriodMaps.Four

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 6000

/-! §4.4. On each flat copy of the tensor unit the restricted class has
trivial linear action. A peripheral generator has finite order and hence
zero translation. The same holds for the marking rotations. Linearity
of the canonical lift then makes the restricted interval germ zero. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module LinearMap LeanK6.ColoredSpheres.Bar
open Atlas Pentagon Unpack Cochain
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k : Type*} [Field k] {X : Type*} [AddCommGroup X] [Module k X]
  {G : Type*} [Group G] (q : Period k G (Dual k X)) (r : ℕ)

/-- A flat section of the primal block on a four-point restriction. -/
structure FlatCoefficient where
  f : Four.Framed r →* G
  x : X
  fixed : ∀ g z, q.T (f g) z x = z x

variable {q r}

def FlatCoefficient.scalar (a : FlatCoefficient q r) : Period k (Four.Framed r) k where
  T := 1
  b g := q.b (a.f g) a.x
  cross g h := by
    rw [map_mul, q.cross, LinearMap.add_apply, a.fixed]
    rfl

theorem constant_principal [CharZero k] [NeZero r] (p : Period k (Four.Framed r) k)
    (h : ∀ g, p.T g = 1) : p.Principal := by
  have torsion (g : Four.Framed r) (hg : g ^ r = 1) : p.act g 0 = 0 := by
    have z := p.multiple g (h g) r
    rw [hg, p.b_one, ← Nat.cast_smul_eq_nsmul k] at z
    have zero := (smul_eq_zero.mp z.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne r))
    rw [Period.act, map_zero, zero, add_zero]
  obtain ⟨h₀, h₁, _⟩ := Four.peripheral_powers r 1
  apply p.principal_iff.mpr
  refine ⟨0, p.fixed_of_generators (Four.generate r) ?_⟩
  rintro g (rfl | rfl | ⟨i, rfl⟩)
  · exact torsion _ h₀
  · exact torsion _ h₁
  · exact torsion _ (Four.rotation_power r i)

variable {B : Type*} [Ring B] [Algebra k B] {Ω : Type*}
  (D : Form I (Dual k (Payload k B 3)) Ω)

/-- The germ is obtained by evaluating the canonical representative
of the pullback class paired with a flat section. -/
def labelGerm (q : Period k G (Dual k X)) (r : ℕ) (z : Payload k B 3) : Prop :=
  ∃ (a : FlatCoefficient q r) (L : H1 a.scalar.T →ₗ[k] (I → k)),
    Form.Agree D (LeanK6.PeriodMaps.Family.ofPrimitive (L (cls a.scalar)))
      (probe z) standard standard

theorem label_zero [CharZero k] [NeZero r] {z : Payload k B 3}
    (h : labelGerm D q r z) : Form.ZeroAlong D (probe z) standard := by
  obtain ⟨a, L, hL⟩ := h
  have zero := (class_zero a.scalar).mpr (constant_principal a.scalar (fun _ => rfl))
  rw [zero, map_zero] at hL
  intro t i hi
  filter_upwards [hL t i t hi (Set.mem_univ _)] with s hs
  exact hs.trans (sub_self 0)

theorem label_span_zero [CharZero k] [NeZero r] {z : Payload k B 3}
    (h : z ∈ Submodule.span k {u | labelGerm D q r u}) :
    Form.ZeroAlong D (probe z) standard := by
  induction h using Submodule.span_induction with
  | mem u hu => exact label_zero D hu
  | zero =>
    intro t i _
    refine Filter.Eventually.of_forall fun s => ?_
    let f := (D.g i (standard s)).toAdd - (D.g i (standard t)).toAdd
    change f 0 = 0
    exact map_zero f
  | add u v _ _ hu hv =>
    intro t i hi
    filter_upwards [hu t i hi, hv t i hi] with s hs ht
    let f := (D.g i (standard s)).toAdd - (D.g i (standard t)).toAdd
    change f u = 0 at hs
    change f v = 0 at ht
    change f (u + v) = 0
    rw [map_add, hs, ht, zero_add]
  | smul c u _ hu =>
    intro t i hi
    filter_upwards [hu t i hi] with s hs
    let f := (D.g i (standard s)).toAdd - (D.g i (standard t)).toAdd
    change f u = 0 at hs
    change f (c • u) = 0
    rw [map_smul, hs, smul_zero]

end LeanK6.PeriodMaps.Canonical
end
