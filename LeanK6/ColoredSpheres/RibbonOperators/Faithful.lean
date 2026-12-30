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

public import LeanK6.ColoredSpheres.RibbonOperators.Dual
public import LeanK6.ColoredSpheres.RibbonOperators.Frame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Faithfulness of the full family of surviving diagonal color spaces -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  {A : Type*} [AddCommGroup A] [Module k A] (ρ : J ⊗[k] J →ₐ[k] Module.End k A)
local notation "S" => antipode k (A:=J)
local notation "X" => fun i => Fin (d i) → k

theorem through (i : Fin n) (F : Module.End k (X i)) (hF : F ≠ 0)
    (G : Module.End k (X i)) :
    ∃ f g : Fin (d i) → J, G = ∑ j, simple e i (f j) * F * simple e i (g j) := by
  obtain ⟨v,hv⟩ : ∃ v, F v ≠ 0 := by
    by_contra! h
    exact hF (LinearMap.ext h)
  let b := Pi.basisFun k (Fin (d i))
  choose f hf using fun j => transitive (simple e i) (simple_surj e i) hv (G (b j))
  choose g hg using fun j => simple_surj e i ((b.coord j).smulRight v)
  refine ⟨f,g,LinearMap.ext fun x => ?_⟩
  simp only [LinearMap.sum_apply,mul_apply_eq_comp,hg,LinearMap.smulRight_apply,
    map_smul,hf]
  have H := congrArg G (b.sum_repr x)
  rw [map_sum] at H
  simp only [map_smul] at H
  exact H.symm

theorem block_cut (i : Fin n) :
    ∃ a : J, simple e i a = 1 ∧ ∀ j, j ≠ i → simple e j a = 0 := by
  obtain ⟨a,ha⟩ := e.surjective (Pi.single i 1)
  refine ⟨a,?_,?_⟩
  · change Matrix.toLinAlgEquiv' (e a i) = 1
    rw [ha,Pi.single_eq_same,map_one]
  · intro j hj
    change Matrix.toLinAlgEquiv' (e a j) = 0
    rw [ha,Pi.single_eq_of_ne hj,map_zero]

variable (f : ∀ i, Module.End k (Fin (d i) → k) →ₗ[k] A)
  (he : ∀ i, Equivariant (endAction (simple e i)) ρ (f i))
  (hs : Function.Involutive (antipode k (A:=J))) (hf : ∀ i, ∃ v, f i v ≠ 0)

include he hs hf in
theorem block_inj (i : Fin n) : Function.Injective (f i) := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr fun F hF => ?_
  change F = 0
  by_contra h
  obtain ⟨G,hG⟩ := hf i
  obtain ⟨a,b,hg⟩ := through e i F h G
  apply hG
  rw [hg,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have H := he i (a j ⊗ₜ[k] S (b j)) F
  rw [endAction_apply,hs,show f i F = 0 from hF,map_zero] at H
  exact H

def blocksIn : J →ₗ[k] A := ∑ i, (f i).comp (simple e i).toLinearMap

include he hs hf in
theorem blocksIn_inj : Function.Injective (blocksIn e f) := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr fun g hg => ?_
  change g = 0
  apply eq_of_slots e
  intro i
  obtain ⟨a,ha,ha'⟩ := block_cut e i
  have H := congrArg (ρ (a ⊗ₜ[k] (1:J))) (show blocksIn e f g = 0 from hg)
  simp only [blocksIn,LinearMap.sum_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_sum,map_zero,← he _ _ _,endAction_apply,antipode_one,map_one,mul_one] at H
  rw [Finset.sum_eq_single i,ha,one_mul] at H
  · have hi : simple e i g = simple e i 0 :=
      block_inj e ρ f he hs hf i (H.trans (by rw [map_zero,map_zero]))
    exact Matrix.toLinAlgEquiv'.injective hi
  · intro j _ hj
    rw [ha' j hj,zero_mul,map_zero]
  · simp

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


