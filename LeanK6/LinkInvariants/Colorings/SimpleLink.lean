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

public import LeanK6.LinkInvariants.Braiding.Evaluation
public import LeanK6.Rigidity.SphereComparisons.PostLattice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 6500
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.ClosedBraids
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.Statements LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon LeanK6.Statements.Links Braiding

abbrev Closed (n : ℕ) := Σ q : List (Fin n), DiskBraids.colored q

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)

def term (w : Closed n) : K :=
  LinearMap.trace K _ (artinLoops ρ T w.1 w.2).val.toLinearMap

variable (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

theorem drawn_closure (L : FramedLink (Fin n)) :
    ∃ (q : List (Fin n)) (u : Script q q),
      NoBends u.draw ∧ L = Closure.close u.draw ∧
        Links.value (Code.simple ρ) T hs u.draw =
          Closure.matrix ρ q q (artinLoops ρ T q u.braid).val := by
  obtain ⟨q,u,hd,h⟩ := braid_closure L
  exact ⟨q,u,hd,h,u.operator ρ T hs⟩

variable [CharZero K] [∀ i, NeZero (d i)]

theorem single_closure (L : FramedLink (Fin n)) :
    ∃ (q : List (Fin n)) (u : Script q q), L = Closure.close u.draw ∧
      L.value (Code.simple ρ) T hs ρ = term ρ T ⟨q,u.braid⟩ := by
  obtain ⟨q,u,_,rfl,he⟩ := drawn_closure ρ T hs L
  refine ⟨q,u,rfl,?_⟩
  rw [Closure.close_trace,he]
  exact (LinearMap.trace_eq_matrix_trace K (Closure.basis ρ q) _).symm

theorem simple_trace (L : FramedLink (Fin n)) :
    ∃ (q : List (Fin n)) (u : Script q q) (l : ℕ),
      L = Closure.close u.draw ∧ 0 < l ∧ u.braid ^ l ∈ DiskBraids.pure (DiskBraids.colored q) ∧
      L.value (Code.simple ρ) T hs ρ =
        ∑ i, (d i : K) * LinearMap.trace K _ (postcompositionAction ρ T i q u.braid) := by
  obtain ⟨q,u,h,he⟩ := single_closure ρ T hs L
  obtain ⟨l,hl,hp⟩ := exists_positive_pure_power q u.braid
  exact ⟨q,u,l,h,hl,hp,he.trans (loop_trace ρ T q u.braid)⟩

end LeanK6.Divisibility.ClosedBraids
end
