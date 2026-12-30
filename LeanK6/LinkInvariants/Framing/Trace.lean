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

public import LeanK6.LinkInvariants.Framing.Change
public import LeanK6.LinkInvariants.Colorings.SimpleLink

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Framing
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon
open scoped Kronecker Matrix
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J] [CharZero K]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))
open Braiding

theorem oriented_closure (U : OrientedLink (Fin n)) :
    ∃ (q : List (Fin n)) (u : Script q q), U = forget (Closure.close u.draw) ∧
      ∀ L : FramedLink (Fin n), forget L = U → ∃ z : K, TwistProduct ρ T hs z ∧
        L.value (Code.simple ρ) T hs ρ = z * ClosedBraids.term ρ T ⟨q,u.braid⟩ := by
  obtain ⟨M,rfl⟩ := onto U
  obtain ⟨q,u,hM,ht⟩ := ClosedBraids.single_closure ρ T hs M
  refine ⟨q,u,congrArg forget hM,fun L hL => ?_⟩
  obtain ⟨z,hz,e⟩ := change ρ T hs L M hL
  exact ⟨z,hz,e.trans (congrArg (z * ·) ht)⟩

theorem oriented_trace (U : OrientedLink (Fin n)) :
    ∃ (q : List (Fin n)) (u : Script q q) (l : ℕ),
      U = forget (Closure.close u.draw) ∧ 0 < l ∧ u.braid ^ l ∈ DiskBraids.pure (DiskBraids.colored q) ∧
      ∀ L : FramedLink (Fin n), forget L = U → ∃ (z : K) (r : ℕ), TwistProduct ρ T hs z ∧
        0 < r ∧ z ^ r = 1 ∧ L.value (Code.simple ρ) T hs ρ =
          z * ∑ i, (d i : K) * LinearMap.trace K _ (postcompositionAction ρ T i q u.braid) := by
  obtain ⟨q,u,hU,ht⟩ := oriented_closure ρ T hs U
  obtain ⟨l,hl,hp⟩ := exists_positive_pure_power q u.braid
  refine ⟨q,u,l,hU,hl,hp,fun L hL => ?_⟩
  obtain ⟨z,hz,e⟩ := ht L hL
  obtain ⟨r,hr,he⟩ := hz.torsion
  exact ⟨z,r,hz,hr,he,e.trans (congrArg (z * ·) (loop_trace ρ T q u.braid))⟩

end LeanK6.Divisibility.Framing
end
