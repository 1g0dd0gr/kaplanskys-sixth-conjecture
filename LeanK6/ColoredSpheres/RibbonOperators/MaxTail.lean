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

public import LeanK6.ColoredSpheres.RibbonOperators.Tails

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Maximal equivariant ideals missing every tail -/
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

variable (ρ : J →ₐ[k] Module.End k A) (δ : A →ₐ[k] A) (W : Submodule k A)

structure MaximalAvoid (U : Submodule k A) : Prop extends Good ρ δ U where
  avoid : NoTail W U
  maximal : ∀ V, Good ρ δ V → U ≤ V → NoTail W V → V ≤ U

variable {ρ δ W} {U : Submodule k A}

theorem good_chain (s : Set (Submodule k A)) (h : ∀ V ∈ s, Good ρ δ V)
    (hn : s.Nonempty) (hc : IsChain (· ≤ ·) s) : Good ρ δ (sSup s) := by
  have mem (x : A) : x ∈ sSup s ↔ ∃ V ∈ s, x ∈ V :=
    Submodule.mem_sSup_of_directed hn hc.directedOn
  constructor
  · intro g x hx
    obtain ⟨V,hV,hx⟩ := (mem x).mp hx
    exact le_sSup hV ((h V hV).stable g x hx)
  · intro x hx
    obtain ⟨V,hV,hx⟩ := (mem x).mp hx
    exact le_sSup hV ((h V hV).scale x hx)
  · intro x hx y
    obtain ⟨V,hV,hx⟩ := (mem x).mp hx
    exact le_sSup hV ((h V hV).right x hx y)

theorem maximal_tail (G : Generated ρ δ W) (hU : Good ρ δ U) (hn : NoTail W U) :
    ∃ V, U ≤ V ∧ MaximalAvoid ρ δ W V := by
  let s := {V | Good ρ δ V ∧ NoTail W V}
  have chain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ z ∈ s, ∀ v ∈ c, v ≤ z := by
    intro c h hc y hy
    have he : c.Nonempty := ⟨y,hy⟩
    refine ⟨sSup c,⟨good_chain c (fun v hv => (h hv).1) he hc,?_⟩,fun v hv => le_sSup hv⟩
    intro n hn'
    have hk := (Submodule.fg_iff_compact _).mp (G.fg.pow n)
    obtain ⟨v,hv,hv'⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp
      hk c he hc.directedOn hn'
    exact (h hv).2 n hv'
  obtain ⟨V,hV,h⟩ := zorn_le_nonempty₀ s chain U ⟨hU,hn⟩
  exact ⟨V,hV,h.1.1,h.1.2,fun Y hY hVY hy => h.2 ⟨hY,hy⟩ hVY⟩

def idealOf {T : Crossing k J} (hU : Good ρ δ U) (hb : Channel.Braided ρ T) : Ideal A where
  carrier := U
  add_mem' := U.add_mem
  zero_mem' := U.zero_mem
  smul_mem' x y hy := hU.left hb x y hy

instance {T : Crossing k J} (hU : Good ρ δ U) (hb : Channel.Braided ρ T) :
    (idealOf hU hb).IsTwoSided where
  mul_mem_of_left := fun _ hx => hU.right _ hx _

end Tails
end LeanK6.ColoredSpheres.Braid


