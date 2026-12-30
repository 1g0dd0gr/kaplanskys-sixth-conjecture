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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Word
public import LeanK6.InvariantTensors.Contractions.Meridian

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Closed braids and sums of coupon-free links (§§5.1–5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors


open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian.BraidClosure

variable {L : Type*} [Field L] (f : AlgebraicClosure ℚ →+* L)
    {p : ℕ} [Fact p.Prime]

theorem links_zero : LinkValue f p 0 := by
  refine ⟨0,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
  simp

theorem links_add {x y : PadicAlgCl p} (hx : LinkValue f p x) (hy : LinkValue f p y) :
    LinkValue f p (x+y) := by
  obtain ⟨n,a,u,B,hB,ex⟩ := hx
  obtain ⟨m,b,v,C,hC,ey⟩ := hy
  let e : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  refine ⟨n+m,a+b,Sum.elim u v ∘ e, Sum.elim B C ∘ e,?_,?_⟩
  · intro i
    change ClosedBraid f p (Sum.elim B C (e i))
    cases e i with
    | inl j => exact hB j
    | inr j => exact hC j
  · rw [← e.symm.sum_comp,Fintype.sum_sum_type]
    simp only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr,Int.cast_add]
    rw [ex,ey]
    ring

variable {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {n : ℕ} {d : Fin n → ℕ}
    (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d) (T : Crossing (PadicAlgCl p) J)

/-- The arithmetic hypotheses concern braid words. Turns and framing changes in a signed
diagram are represented within the braid calculus. -/
def BraidLinks : Prop :=
  ∀ (w : List (Fin n)) (β : (RibbonOperators.word ρ w).X ≃ₗ[PadicAlgCl p] (RibbonOperators.word ρ w).X),
    RibbonOperators.Moves ρ T (p := w) (q := w) β →
    ∀ (θ : PadicAlgCl p) (r : ℕ), 0 < r → θ^r = 1 →
    LinkValue f p (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap)

theorem BraidLinks.closures (h : BraidLinks f ρ T) :
    Closures ρ T (LinkValue f p) where
  zero := links_zero f
  add := links_add f
  closed w β hβ := by
    simpa only [one_mul] using h w β hβ 1 1 Nat.one_pos (one_pow _)

end LeanK6.Ribbon
