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

public import LeanK6.ColoredSpheres.RibbonOperators.Matrix
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-! # Factorizability from the dimension bound by the two ordered monomial systems -/
noncomputable section
open LeanK6.RegularTrace
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace BuildDouble
open LeanK6.Power.Half LeanK6.GroundField LeanK6.Power.Half.Double LeanK6.TraceBounds
variable {ι : Type*} [Fintype ι] {t : Table ι} {x : Slot ι → k} (P : Pair t x J)
  (G : Leg.Generates k P.R P.A)
  (M : Leg.Model (baseLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
    (HopfAlgebra.antipode k) P.R)
  (U : Leg.Model (dualLeg t x) (Bialgebra.comulAlgHom k J) (Bialgebra.counitAlgHom k J)
    (HopfAlgebra.antipode k) P.A)

def fwdMon (a : ι × ι) := P.R a.1 * P.A a.2

def revMon (a : ι × ι) := P.A a.1 * P.R a.2

include M U in
theorem revSpan (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
    (ht : Submodule.span k (Set.range (fwdMon P)) = ⊤) :
    Submodule.span k (Set.range (revMon P)) = ⊤ := by
  let N := Submodule.span k (Set.range (revMon P))
  have aux (a : J) (h : a ∈ Submodule.span k (Set.range (fwdMon P))) : HopfAlgebra.antipode k a ∈ N := by
    induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨i,j⟩,rfl⟩ := ha
      change HopfAlgebra.antipode k (P.R i * P.A j) ∈ N
      rw [antipode_product k,M.anti,U.anti]
      simp only [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
      exact N.sum_mem fun a _ => N.sum_mem fun b _ =>
        N.smul_mem _ (N.smul_mem _ (Submodule.subset_span (Set.mem_range_self (b,a))))
    | zero => rw [map_zero]; exact N.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact N.add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact N.smul_mem _ ha
  apply eq_top_iff.mpr
  intro a _
  obtain ⟨b,rfl⟩ := hs.surjective a
  exact aux b (by rw [ht]; trivial)

theorem bijective_of_orders [Module.Finite k J] (T : Crossing k J) {ι : Type*} [Fintype ι]
    (f g : ι → J) (a : Submodule.span k (Set.range f) = ⊤)
    (b : Submodule.span k (Set.range g) = ⊤)
    (hc : Fintype.card ι ≤ finrank k J)
    (e : ∀ x : Module.Dual k J, T.drinfeld x = ∑ i, x (f i) • g i) :
    Function.Bijective T.drinfeld := by
  have hl : LinearIndependent k g := by
    exact linearIndependent_of_top_le_span_of_card_le_finrank b.ge hc
  have hi : Function.Injective T.drinfeld := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x hx => ?_
    have h : (∑ i, x (f i) • g i) = 0 := (e x).symm.trans hx
    have h' := Fintype.linearIndependent_iff.mp hl _ h
    have h'' : (⊤ : Submodule k J) ≤ LinearMap.ker x := by
      rw [← a,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact h' i
    exact LinearMap.ext fun y => (h'' (Submodule.mem_top : y ∈ (⊤ : Submodule k J)) : y ∈ LinearMap.ker x)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).mp hi⟩

theorem canonical_bijective [Module.Finite k J]
    (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
    (ht : Submodule.span k (Set.range (fwdMon P)) = ⊤) (hc : Fintype.card ι ^ 2 ≤ finrank k J) :
    Function.Bijective (canonical P G M U).drinfeld := by
  refine bijective_of_orders _ (fwdMon P) (revMon P) ht (revSpan P M U hs ht) ?_ ?_
  · simpa only [Fintype.card_prod,pow_two] using hc
  intro f
  let z := (Fintype.equivFin ι).symm
  let F := fun i j => f (P.R i * P.A j) • (P.A i * P.R j)
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, F (z i) (z j)) = ∑ i, ∑ j, F i j
  rw [← z.sum_comp (fun i => ∑ j, F i j)]
  exact Finset.sum_congr rfl fun i _ => z.sum_comp (F (z i))

end BuildDouble

end LeanK6.ColoredSpheres.Braid

