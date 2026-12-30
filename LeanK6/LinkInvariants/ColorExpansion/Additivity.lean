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

public import LeanK6.LinkInvariants.ColorExpansion.Assignments
public import LeanK6.LinkInvariants.SphericalLinks.Reduction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ColorExpansion
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open Tints LinkPosition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {C D V : Type} {π : C → D}
    {a b c d e : Ends D} {A B E F X Y Z : Ends C}

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon Colors

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {δ : Fin n → ℕ} {N : D → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K δ} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    (S : ∀ i, Summands ρ (P i))

open Spatial LinkApprox SphericalLinks StereoChange

variable [CharZero K] [∀ i, NeZero (δ i)] (T : LeanK6.ColoredSpheres.Braid.Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

theorem polygon_sum [Fintype V] {m : ℕ} [NeZero m] {z : V → Fin m → E3}
    (p : Polygon z) (a : V → D) (w : V → ℤ) :
    (p.link a w).value P T hs ρ =
      ∑ j : Assignment S a, (p.link (colors S a j) w).value (Code.simple ρ) T hs ρ := by
  obtain ⟨e,h⟩ := coloring_equiv S p a w
  refine (closed_sum S T hs (p.adjust a w)).trans ?_
  apply Fintype.sum_equiv e
  intro j
  rw [h]
  rfl

theorem component_sum [Fintype V] {L : SphereLink V} (F : SphereFraming L) (a : V → D) :
    evaluate ρ T hs P (classOf F a) =
      ∑ j : Assignment S a, evaluate ρ T hs (Code.simple ρ) (classOf F (colors S a j)) := by
  let : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  obtain ⟨s,p,h⟩ := L.exists_positive_chart
  obtain ⟨_,_,_,_,_,_,v⟩ := Strands.in_chart F h p
  simp only [evaluate,Strands.rep_canonical v p]
  exact polygon_sum S T hs _ _ _

end LeanK6.Divisibility.ColorExpansion
end

