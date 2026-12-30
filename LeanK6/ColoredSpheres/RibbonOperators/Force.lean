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

public import LeanK6.ColoredSpheres.RibbonOperators.Minimal
public import LeanK6.ColoredSpheres.RibbonOperators.Orbit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # A minimal dependence has at least two distinct degrees -/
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
variable {I : Type*} [Fintype I] {x : I → A} {s : Finset I}
variable {T : Crossing k J}

theorem product_nonzero (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hU : Good ρ δ U) (hV : Good ρ δ V) (hu : U ≠ ⊥) (hv : V ≠ ⊥) :
    ¬ U * V ≤ ⊥ := by
  obtain ⟨n,h⟩ := hp _ hU hu
  obtain ⟨m,h'⟩ := hp _ hV hv
  intro h₀
  apply hn (n+m)
  rw [pow_add]
  exact le_trans (Submodule.mul_le.mpr fun _ hx _ hy =>
    Submodule.mul_mem_mul (h hx) (h' hy)) h₀

theorem orbit_nonzero (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) {z : A} {n : ℕ} (hz : z ∈ W ^ n) (hne : z ≠ 0)
    (hU : Good ρ δ U) (hu : U ≠ ⊥) (h : ∀ u ∈ U, ∀ g, ρ g z * u = 0) : False := by
  have hV : orbit ρ z * ⊤ ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨z,?_,hne⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (orbit_self ρ z)
      (show (1:A) ∈ (⊤ : Submodule k A) from Submodule.mem_top)
  apply product_nonzero hn hp (orbit_good G hz) hU hV hu
  rw [mul_assoc,Submodule.mul_le]
  rintro _ ⟨g,rfl⟩ u hu'
  have H : ⊤ * U ≤ U := Submodule.mul_le.mpr fun y _ x hx => hU.left hb y x hx
  exact h u (H hu') g

theorem pair [CharZero k] (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J)))
    {d : I → ℕ} (hd : Function.Injective d)
    (hx : ∀ i, x i ∈ W ^ d i) (he : ∀ i, x i ≠ 0) (h : Minimal ρ x s) :
    ∃ i ∈ s, ∃ j ∈ s, d j < d i := by
  classical
  obtain ⟨b,hb',hn'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn'
  have hsi : i ∈ s := Classical.byContradiction fun hi' => hi (hb'.1 i hi')
  by_cases H : ∃ j ∈ s, j ≠ i
  · obtain ⟨j,hj,hji⟩ := H
    rcases lt_or_gt_of_ne (hd.ne hji) with h'|h'
    · exact ⟨i,hsi,j,hj,h'⟩
    · exact ⟨j,hj,i,hsi,h'⟩
  exfalso
  apply orbit_nonzero G hn hp hb (hx i) (he i) (good_image G hs hx s i) (h.nonzero hsi)
  rintro _ ⟨c,hc,rfl⟩ g
  have e := hc.2 g
  rw [Finset.sum_eq_single i] at e
  · exact e
  · intro j _ hji
    rw [hc.1 j (fun hj => H ⟨j,hj,hji⟩),mul_zero]
  · simp

theorem find_pair [CharZero k] [Module.Finite k J] [Nontrivial A]
    (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J))) :
    ∃ (n : ℕ) (x : Fin n → A) (d : Fin n → ℕ) (s : Finset (Fin n)),
      (∀ i, x i ∈ W ^ d i) ∧ Minimal ρ x s ∧ ∃ i ∈ s, ∃ j ∈ s, d j < d i := by
  classical
  let b := Module.finBasis k J
  let n := Fintype.card (Fin (finrank k J)) + 1
  let d (i : Fin n) := i.val + 1
  have hd : Function.Injective d := fun i j e => Fin.ext (Nat.succ.inj e)
  have hx (i : Fin n) : ∃ x ∈ W ^ d i, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (fun h => hn (d i) h.le)
  choose x hx he using hx
  have H : relations ρ x Finset.univ ≠ ⊥ := by
    intro h
    apply Nat.not_succ_le_self (Fintype.card (Fin (finrank k J)))
    apply independent_bound b x hb
    intro c hc
    have h' : c ∈ relations ρ x Finset.univ := ⟨by simp,hc⟩
    exact h.le h'
  obtain ⟨s,h⟩ := minimal H
  exact ⟨n,x,d,s,hx,h,pair G hn hp hb hs hd hx he h⟩

end Tails
end LeanK6.ColoredSpheres.Braid


