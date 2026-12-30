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

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open scoped TensorProduct
variable {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]

variable [Algebra R B] {M : Type u} [AddCommGroup M] [Module B M] [Module R M]
    [IsScalarTower R B M]

theorem trivial_of_fields [Module.Finite B M]
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Subsingleton (K ⊗[R] M)) :
    Subsingleton M := by
  by_contra! a
  let : Nontrivial M := a
  have ha : Module.annihilator B M ≠ ⊤ := by
    intro e
    have g : (1 : B) ∈ Module.annihilator B M := e.symm ▸ Submodule.mem_top
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    exact hx ((one_smul B x).symm.trans (Module.mem_annihilator.mp g x))
  obtain ⟨P,hP,hb⟩ := Ideal.exists_le_maximal _ ha
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  have e : (⊤ : Submodule B M) ≤ P • (⊤ : Submodule B M) := by
    intro x _
    have hi := h (B ⧸ P)
    have z : (1 : B ⧸ P) ⊗ₜ[R] x = 0 := Subsingleton.elim _ _
    have y : (1 : B ⧸ P) ⊗ₜ[B] x = 0 :=
      (congrArg (TensorProduct.mapOfCompatibleSMul B R B (B ⧸ P) M) z).trans (map_zero _)
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, y, map_zero]
  obtain ⟨b,k,s⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P
    (⊤ : Submodule B M) Module.Finite.fg_top e
  have l : b ∈ P := hb ((Module.mem_annihilator).mpr fun x => s x trivial)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using P.sub_mem l k))

end LeanK6.Divisibility.RootRatios.CompareFiber
end
