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

import Mathlib.RingTheory.Valuation.LocalSubring
public import LeanK6.InvariantTensors.TensorLattice.Complete

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.TensorLattice
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField Module
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I J k : Type*} [Field k] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {d : I → ℕ}

variable {p : ℕ} [Fact p.Prime] [Algebra (Padic p) k] (ι : k →ₐ[Padic p] PadicAlgCl p)

def Over (p : ℕ) [Fact p.Prime] [Algebra (Padic p) k] (O : ValuationSubring k) : Prop :=
  ∀ x : Padic p, algebraMap (Padic p) k x ∈ O ↔ ‖x‖ ≤ 1

theorem over_baseRing : Over p (baseRing ι) := by
  intro x
  rw [mem_baseRing,ι.commutes,PadicAlgCl.norm_extends]

theorem Over.proper {O : ValuationSubring k} (h : Over p O) : O ≠ ⊤ := by
  intro e
  have hu := (h (p : Padic p)⁻¹).mp (by rw [e]; exact ValuationSubring.mem_top _)
  apply inv_prime_not_integral (p := p)
  rw [← integral_iff,mem_integers_iff]
  simpa only [map_inv₀,map_natCast] using
    (PadicAlgCl.norm_extends p (p : Padic p)⁻¹).le.trans hu

theorem valuation_eq [FiniteDimensional (Padic p) k] {O : ValuationSubring k}
    (h : Over p O) : baseRing ι = O := by
  let _ := ((algebraMap (Padic p) k).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
  have hT : IsScalarTower (PadicInt p) (Padic p) k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hD := base_dvr ι
  apply ValuationSubring.eq_of_le_of_ne_top _ _ h.proper
  let _ := ((algebraMap (PadicInt p) k).codRestrict O (fun x => by
    rw [IsScalarTower.algebraMap_apply (PadicInt p) (Padic p) k]
    exact (h _).mpr x.property)).toAlgebra
  have hU : IsScalarTower (PadicInt p) O k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro x hx
  have hi : IsIntegral O x := (integral_of_embedding_norm_le_one ι x
    ((mem_baseRing ι x).mp hx)).tower_top
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact y.property

theorem extends_ground :
    let _ := ι.toRingHom.toAlgebra
    ∀ E : IntermediateField k (PadicAlgCl p),
      ((integers p).comap E.val.toRingHom).comap (algebraMap k E) = baseRing ι := by
  intro _ E
  ext x
  rw [ValuationSubring.mem_comap,ValuationSubring.mem_comap]
  change E.val (algebraMap k E x) ∈ integers p ↔ ι x ∈ integers p
  rw [E.val.commutes]
  rfl

end LeanK6.Divisibility.TensorLattice
end
