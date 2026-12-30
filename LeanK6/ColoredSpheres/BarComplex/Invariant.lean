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

public import LeanK6.ColoredSpheres.BarComplex.InvolutiveAction
public import Mathlib.Algebra.Algebra.Unitization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.2: the unitization of a nonunital module algebra

We construct the normalized integral by splitting the counit, and extend
the action to the unitization by the counit on the unit.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

/-- Existence of a normalized left integral, from semisimplicity. -/
theorem normalized_integral (k J : Type*) [Field k] [Ring J] [HopfAlgebra k J]
    [IsSemisimpleRing J] :
    ∃ e : J, counit (R := k) e = 1 ∧ ∀ h : J, h*e = counit (R := k) h • e := by
  let ε := Bialgebra.counitAlgHom k J
  let I : Ideal J := RingHom.ker ε.toRingHom
  obtain ⟨U,hU⟩ := exists_isCompl I
  have h1 : (1:J) ∈ I ⊔ U := by rw [hU.sup_eq_top]; trivial
  obtain ⟨a,ha,e,he,hae⟩ := Submodule.mem_sup.mp h1
  have hε : ε e = 1 := by
    have h := congrArg ε hae
    rw [map_add, show ε a = 0 from ha, zero_add, map_one] at h
    exact h
  refine ⟨e,hε,?_⟩
  intro h
  change h*e = ε h • e
  rw [Algebra.smul_def]
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hU.disjoint
  · change ε (h*e - algebraMap k J (ε h)*e) = 0
    rw [map_sub,map_mul,map_mul,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
  · exact U.sub_mem (U.mul_mem_left _ he) (U.mul_mem_left _ he)

variable {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
  [SMulCommClass k A A]

variable (ρ : J →ₐ[k] Module.End k A)

/-- The direct sum of the counit and the given action. -/
def onUnit : J →ₐ[k] Module.End k (Unitization k A) where
  toFun h := (Unitization.linearEquiv k k A).symm.toLinearMap.comp
    ((LinearMap.prodMap (counit (R := k) h • (LinearMap.id : k →ₗ[k] k)) (ρ h)).comp
      (Unitization.linearEquiv k k A).toLinearMap)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Unitization.ext
    · change counit (R := k) (x+y) * z.fst = counit x * z.fst + counit y * z.fst
      rw [map_add,add_mul]
    · change ρ (x+y) z.snd = ρ x z.snd + ρ y z.snd
      rw [map_add];rfl
  map_zero' := by
    apply LinearMap.ext
    intro z
    apply Unitization.ext
    · change counit (R := k) (0:J) * z.fst = 0
      rw [map_zero,zero_mul]
    · change ρ 0 z.snd = 0
      rw [map_zero];rfl
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Unitization.ext
    · change counit (R := k) (1:J) * z.fst = z.fst
      rw [Bialgebra.counit_one,one_mul]
    · change ρ 1 z.snd = z.snd
      rw [map_one];rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    apply Unitization.ext
    · change counit (R := k) (x*y) * z.fst = counit x * (counit y * z.fst)
      rw [Bialgebra.counit_mul,mul_assoc]
    · change ρ (x*y) z.snd = ρ x (ρ y z.snd)
      rw [map_mul];rfl
  commutes' c := by
    apply LinearMap.ext
    intro z
    apply Unitization.ext
    · change Bialgebra.counitAlgHom k J (algebraMap k J c) * z.fst = c * z.fst
      rw [AlgHom.commutes];rfl
    · change ρ (algebraMap k J c) z.snd = c • z.snd
      rw [AlgHom.commutes];rfl


theorem onUnit_compat
    (hm : ∀ (h : J) (x y : A), ρ h (x * y) =
      ∑ i ∈ (ℛ k h).index, ρ ((ℛ k h).left i) x * ρ ((ℛ k h).right i) y) :
    MultActionCompat (onUnit ρ) := by
  intro h x y
  let r := ℛ k h
  let ε : J →ₗ[k] k := counit
  have he : ∑ i ∈ r.index, ε (r.left i) * ε (r.right i) = ε h := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg ε (sum_counit_smul r)
  have hc : ∑ i ∈ r.index, ε (r.right i) • r.left i = h := by
    simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using
      congrArg (TensorProduct.rid k J) (sum_tmul_counit_eq r)
  have h₁ (a : k) (b : A) : ∑ i ∈ r.index,
      (ε (r.left i) * a) • ρ (r.right i) b = a • ρ h b := by
    simp only [mul_comm _ a, ← smul_smul, ← Finset.smul_sum]
    have hf := congrArg (ρ.toLinearMap.flip b) (sum_counit_smul r)
    rw [map_sum] at hf
    simp only [map_smul] at hf
    exact congrArg (fun z => a • z) hf
  have h₂ (a : k) (b : A) : ∑ i ∈ r.index,
      (ε (r.right i) * a) • ρ (r.left i) b = a • ρ h b := by
    simp only [mul_comm _ a, ← smul_smul, ← Finset.smul_sum]
    have hf := congrArg (ρ.toLinearMap.flip b) hc
    rw [map_sum] at hf
    simp only [map_smul] at hf
    exact congrArg (fun z => a • z) hf
  have hfst (u : J) (v : Unitization k A) : (onUnit ρ u v).fst = ε u * v.fst := rfl
  have hsnd (u : J) (v : Unitization k A) : (onUnit ρ u v).snd = ρ u v.snd := rfl
  apply Unitization.ext
  · change _ = Unitization.fstHom k A (∑ i ∈ r.index, onUnit ρ (r.left i) x * onUnit ρ (r.right i) y)
    rw [map_sum]
    change _ = ∑ i ∈ r.index, (onUnit ρ (r.left i) x * onUnit ρ (r.right i) y).fst
    simp only [Unitization.fst_mul,hfst]
    rw [← he, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_mul_mul_comm _ _ _ _
  · change _ = Unitization.sndHom k k A (∑ i ∈ r.index, onUnit ρ (r.left i) x * onUnit ρ (r.right i) y)
    rw [map_sum]
    change _ = ∑ i ∈ r.index, (onUnit ρ (r.left i) x * onUnit ρ (r.right i) y).snd
    simp only [Unitization.snd_mul, hsnd, hfst, map_add, map_smul, Finset.sum_add_distrib,
      h₁,h₂,hm h]
    rfl

theorem onUnit_one (h : J) : onUnit ρ h 1 = counit (R := k) h • 1 := by
  apply Unitization.ext
  · rfl
  · change ρ h 0 = counit (R := k) h • (0 : A)
    rw [map_zero,smul_zero]

theorem onUnit_inr (h : J) (x : A) :
    onUnit ρ h (x : Unitization k A) = ((ρ h x : A) : Unitization k A) := by
  apply Unitization.ext
  · exact mul_zero _
  · rfl

end LeanK6.ColoredSpheres

