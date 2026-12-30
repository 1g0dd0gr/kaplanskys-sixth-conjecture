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

public import LeanK6.ColoredSpheres.RibbonOperators.Projection
public import LeanK6.ColoredSpheres.RibbonOperators.Transfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Local surjectivity of the bar comparison by Haar projection
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Stalk
universe u v w
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] (m : Ideal R)
open LeanK6.PeriodMaps.InvariantIntegral
variable {J : Type w} [Ring J] [HopfAlgebra k J] [IsSemisimpleRing J]
  [m.IsMaximal] [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k R] [Module.Finite R B]
  (ρ : J →ₐ[k] Module.End k B)
  (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
  (hs : Function.Involutive (antipode k (A:=J)))
  (hinj : Function.Injective (algebraMap R B))
  (hinv : ∀ r : R, algebraMap R B r ∈ RibbonOperators.invSpace ρ)
  (hall : ∀ x ∈ RibbonOperators.invSpace ρ, ∃ r : R, algebraMap R B r = x)

local notation "F" => B ⧸ vert B m
local notation "q" => residue k B m

include hm hu hs hinj hinv hall in
theorem at_full {Q : Type*} [AddCommGroup Q] [Module k Q] [Module.Finite k Q] (g : Q →ₗ[k] B)
    (a : R) (ha : a ∉ m)
    (hmax : ∀ [Nontrivial (F)] [Module.Finite k (F)]
      (σ : J →ₐ[k] Module.End k (F)), Equivariant ρ σ (residue k B m).toLinearMap →
       ScalarInvariants σ → q (algebraMap R B a) ∉ Ring.jacobson (F) →
       IsSemisimpleRing (F) ∧ Function.Bijective ((residue k B m).toLinearMap.comp g))
    (n : ℕ) : Function.Surjective (LocalizedModule.map m.primeCompl (Bar.centralMap k R B n)) := by
  obtain ⟨u,hε,hi⟩ := normalized_integral k J
  obtain ⟨l,hl⟩ := projection ρ hm hinj hinv hall u hi
  have hl1 : l 1 = 1 := by
    apply hinj
    rw [hl,hu _,hε,one_smul,map_one]
  obtain ⟨r,hr⟩ := point (k:=k) m
  haveI : Module.Finite k (F) := residual_finite m r hr
  haveI : Nontrivial (F) := residual_nontrivial m r hr l hl1
  obtain ⟨σ,H⟩ := residual_action m ρ hm hinv
  have hm' := Channel.induced_mul σ ρ q (residue_onto m) H hm
  have hp (x : B) : r (l x) • (1:F) = σ u (q x) := by
    have h := residue_smul m r hr (l x) (1:B)
    rw [Algebra.smul_def,mul_one,map_one,hl] at h
    exact h.symm.trans (H u x)
  have hc := scalars_of_projection σ u hε q (residue_onto m) (fun x => r (l x)) hp
  obtain ⟨hF,hg⟩ := hmax σ H hc (residual_positive m r hr a ha)
  haveI : IsSemisimpleRing (F) := hF
  haveI := Algebra.FiniteType.isNoetherianRing k R
  have h1 := reg_idempotent_ne_zero k (1:F) one_ne_zero (one_mul _)
  apply transfer m r hr (Localization.AtPrime m) q g (residue_onto m)
    (residue_smul m r hr) (fun x => (residue_zero m x).mp) l _ (inv_ne_zero h1) _ hg n
  intro y
  apply smul_left_injective k (one_ne_zero (α:=F))
  exact (hp y).trans (haar_formula σ hm' hs hc u hε hi _)

end Stalk
end LeanK6.ColoredSpheres.Braid
