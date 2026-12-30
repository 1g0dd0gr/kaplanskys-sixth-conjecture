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

public import LeanK6.Rigidity.PeriodMaps.Canonical
public import LeanK6.Rigidity.PeriodMaps.Gerbe
public import LeanK6.Rigidity.PeriodMaps.Four
public import LeanK6.ColoredSpheres.RelativeHomology.Ordered

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4900

/-! §4.5. Restriction to all normalized boundary components. The component
containing the distinguished marking is listed first. Stability and arity
decrease follow from the two inequalities on the size of that subset.
The geometric hypotheses are explicit. In particular, the detection
hypothesis concerns the complete normalized boundary. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Cochain

/-- The member containing the first ordered marking, with both parts stable. -/
abbrev Partition (n : ℕ) :=
  {s : Finset (Fin n) // 2 ≤ s.card ∧ s.card + 2 ≤ n ∧ ∀ x : Fin n, x.val = 0 → x ∈ s}

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E] {r : ℕ}
  {A B : Type} [Group A] [Group B]

theorem clutch_injective (u : Node.Branches (Four.Root r) A B)
    (ρ : u.Glued →* Module.End k E) :
    Function.Injective (restrict ρ u.clutch) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  apply (class_zero (rep ρ z)).mpr
  apply Period.principal_of_surjective _ u.clutch u.clutch_onto
  exact (restriction_zero _ _).mp hc

variable {I : Type} {J : I → Type} [∀ i, Group (J i)]

/-- Data of the successive restrictions of one fixed class. Each clutching
map quotients the two branch rotations by the anti-diagonal root group. -/
structure OrderedBoundary (J : I → Type) [∀ i, Group (J i)]
    (k E : Type*) [Field k] [AddCommGroup E] [Module k E] (r : ℕ) where
  n : I → ℕ
  stable : ∀ i, 3 ≤ n i
  p : ∀ i, Period k (J i) E
  semi : ∀ i, (p i).SplitAction
  three : ∀ i, n i = 3 → Nonempty (J i ≃* Node.Three (Four.Root r))
  left : ∀ i, Partition (n i) → I
  right : ∀ i, Partition (n i) → I
  size₁ : ∀ i d, n (left i d) = d.val.card + 1
  size₂ : ∀ i d, n (right i d) = n i - d.val.card + 1
  node : ∀ i d, Node.Branches (Four.Root r) (J (left i d)) (J (right i d))
  incl : ∀ i d, (node i d).Glued →* J i
  boundary : ∀ i, 5 ≤ n i → (p i).SplitAction →
    localKernel (p i).T (incl i) = ⊥
  harmonic : ∀ i d, ProductForm (((p i).pull (incl i d)).pull (node i d).clutch)
  left_act : ∀ i d a z, (((p i).pull (incl i d)).pull (node i d).clutch).act (a, 1) z =
    (p (left i d)).act a z
  right_act : ∀ i d b z, (((p i).pull (incl i d)).pull (node i d).clutch).act (1, b) z =
    (p (right i d)).act b z

variable (s : OrderedBoundary J k E r)

theorem OrderedBoundary.component (i : I) (d : Partition (s.n i))
    (hl : (s.p (s.left i d)).Principal) (hr : (s.p (s.right i d)).Principal) :
    ((s.p i).pull (s.incl i d)).Principal := by
  let q := (s.p i).pull (s.incl i d)
  apply (class_zero q).mp
  apply clutch_injective (s.node i d) q.T
  rw [map_zero]
  apply (restriction_zero q (s.node i d).clutch).mpr
  apply (s.harmonic i d).principal
  · obtain ⟨x, hx⟩ := (Period.principal_iff _).mp hl
    refine (Period.principal_iff _).mpr ⟨x, fun a => ?_⟩
    exact (s.left_act i d a x).trans (hx a)
  obtain ⟨y, hy⟩ := (Period.principal_iff _).mp hr
  refine (Period.principal_iff _).mpr ⟨y, fun b => ?_⟩
  exact (s.right_act i d b y).trans (hy b)

theorem OrderedBoundary.principal [CharZero k] [NeZero r]
    (four : ∀ i, s.n i = 4 → (s.p i).Principal) (i : I) :
    (s.p i).Principal := by
  suffices ∀ n : ℕ, ∀ j, s.n j = n → (s.p j).Principal from this (s.n i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hj
    have stable := s.stable j
    by_cases a : s.n j = 3
    · obtain ⟨e⟩ := s.three j a
      letI : Finite (J j) := Finite.of_injective e e.injective
      exact (s.p j).finite_group
    by_cases b : s.n j = 4
    · exact four _ b
    apply OrderedPowers.joint_period (s.incl j) (s.p j)
      (s.boundary j (by omega) (s.semi j))
    intro d
    have few := d.property.1
    have many := d.property.2.1
    apply s.component j d
    · exact ih (s.n (s.left j d)) (by rw [s.size₁]; omega) (s.left j d) rfl
    exact ih (s.n (s.right j d)) (by rw [s.size₂]; omega) (s.right j d) rfl

end LeanK6.PeriodMaps.Canonical
end
