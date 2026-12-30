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

public import LeanK6.ColoredSpheres.RibbonOperators.ForceInv
public import LeanK6.ColoredSpheres.RibbonOperators.QuotTail
public import LeanK6.ColoredSpheres.RibbonOperators.Word

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Every equivariant right ideal containing the positive invariants contains a tail -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U V : Submodule k A}
variable {T : Crossing k J}

theorem above [IsSemisimpleRing J] [Module.Finite k J] [CharZero k] [IsAlgClosed k]
    (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (hs : Function.Involutive (antipode k (A:=J))) (H : MaximalAvoid ρ δ W U) :
    ∃ n : ℕ, 0 < n ∧ ∃ x ∈ W ^ n, x ∉ U ∧ x ∈ RibbonOperators.invSpace ρ := by
  let I := idealOf H.toGood hb
  let F := A ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  have hk (x : A) : q x = 0 ↔ x ∈ U := Ideal.Quotient.eq_zero_iff_mem
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k _
  haveI : Nontrivial (A ⧸ I) := by
    obtain ⟨x,hx,h⟩ := Set.not_subset.mp (show ¬ (↑(W ^ 1 : Submodule k A) : Set A) ⊆ U
      from H.avoid 1)
    exact ⟨q x,0,fun e => h ((hk x).mp e)⟩
  obtain ⟨σ,he⟩ := Channel.induced ρ q hq
    (fun g x h => (hk _).mpr (H.stable _ _ ((hk x).mp h)))
  let τ := Ideal.Quotient.liftₐ I (q.comp δ) (fun x hx => (hk _).mpr (H.scale _ hx))
  have hd (x : A) : q (δ x) = τ (q x) := rfl
  have G' := generated_map q hq he hd G
  have hn := avoid_map q hq W H.avoid hk
  have hp := simple_map q hq he hd H hk
  have hb' := Channel.induced_braided _ _ _ q hq he hb
  obtain ⟨n,hpos,y,hy,hne,hy'⟩ := invariant G' hn hp hb' hs
  rw [← Submodule.map_pow] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨u,hu,hui⟩ := normalized_integral k J
  refine ⟨n,hpos,ρ u x,G.pow n _ _ hx,?_,?_⟩
  · intro h
    have e := (hk _).mpr h
    have eq : q (ρ u x) = σ u (q x) := he u x
    rw [eq] at e
    apply hne
    exact (show q x = σ u (q x) by
      change q.toLinearMap x = σ u (q.toLinearMap x)
      rw [hy',hu,one_smul]).trans e
  · intro g
    rw [← mul_apply_eq_comp,← map_mul,hui,map_smul]
    rfl

theorem contains_tail [IsSemisimpleRing J] [Module.Finite k J] [CharZero k] [IsAlgClosed k]
    (G : Generated ρ δ W) (hb : Channel.Braided ρ T)
    (hs : Function.Involutive (antipode k (A:=J))) (hU : Good ρ δ U)
    (hi : ∀ n : ℕ, 0 < n → (W ^ n ⊓ RibbonOperators.invSpace ρ) ≤ U) :
    ∃ n : ℕ, W ^ n ≤ U := by
  by_contra h
  obtain ⟨V,hV,H⟩ := maximal_tail G hU (fun n hn => h ⟨n,hn⟩)
  obtain ⟨n,hn,x,hx,hx',he⟩ := above G hb hs H
  exact hx' (hV (hi n hn ⟨hx,he⟩))

end Tails
end LeanK6.ColoredSpheres.Braid
