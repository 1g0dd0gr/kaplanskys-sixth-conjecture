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

public import LeanK6.Rigidity.PeriodMaps.BoundaryCharts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 5900

/-! Construct the boundary test of §4.5 from lifts and the canonical
forms on the normalized boundary. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
variable {I : Type}

structure LiftedBoundary (J : I → Type) [∀ i, Group (J i)]
    (k E : Type) [Field k] [AddCommGroup E] [Module k E] (r : ℕ) where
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
  charts : ∀ i (h : 5 ≤ n i), (p i).SplitAction →
    Detection.BoundaryCharts h (p i).T (incl i)
  harmonic : ∀ i d, ProductForm (((p i).pull (incl i d)).pull (node i d).clutch)
  left_act : ∀ i d a z, (((p i).pull (incl i d)).pull (node i d).clutch).act (a, 1) z =
    (p (left i d)).act a z
  right_act : ∀ i d b z, (((p i).pull (incl i d)).pull (node i d).clutch).act (1, b) z =
    (p (right i d)).act b z

variable {J : I → Type} [∀ i, Group (J i)]
  {k E : Type} [Field k] [AddCommGroup E] [Module k E] {r : ℕ}

def LiftedBoundary.ordered (c : LiftedBoundary J k E r) : OrderedBoundary J k E r where
  n := c.n
  stable := c.stable
  p := c.p
  semi := c.semi
  three := c.three
  left := c.left
  right := c.right
  size₁ := c.size₁
  size₂ := c.size₂
  node := c.node
  incl := c.incl
  boundary := fun i h s => Detection.boundary_injective h (c.p i).T (c.incl i) (c.charts i h s)
  harmonic := c.harmonic
  left_act := c.left_act
  right_act := c.right_act

end LeanK6.PeriodMaps.Canonical
