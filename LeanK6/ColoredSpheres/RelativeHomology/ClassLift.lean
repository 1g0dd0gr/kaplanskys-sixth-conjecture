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

public import LeanK6.ColoredSpheres.RelativeHomology.SyncScalar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Bar Unpack
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 3600
attribute [local instance low] coeffCommutes tensModule
universe u v w

/-! Restrict scalars on the quotient once, with the two cycle
presentations kept distinct. -/
variable (k : Type u) (R B : Type v) [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

def toClass : targetCycles k B 3 →ₗ[k] targetHH k R B 3 :=
  (targetBound k B 3).mkQ

def multiplyCycle (x : R) (z : targetCycles k B 3) : targetCycles k B 3 :=
  let u : cyR k R B (differential k B) 3 := z
  x • u

theorem multiplyCycle_val (x : R) (z : targetCycles k B 3) :
    (multiplyCycle k R B x z).val = x • z.val := rfl

theorem toClass_smul (x : R) (z : targetCycles k B 3) :
    x • toClass k R B z = toClass k R B (multiplyCycle k R B x z) :=
  let u : cyR k R B (differential k B) 3 := z
  (map_smul (bdR k R B (differential k B) 3).mkQ x u).symm

theorem toClass_onto : Function.Surjective (toClass k R B) :=
  (targetBound k B 3).mkQ_surjective

theorem refine_family {A : Type w} {V N : Type*} [AddCommGroup V] [AddCommGroup N]
    [Module k V] [Module k N] [Module R N] [Module.Finite R N]
    (q : V →ₗ[k] N) (hq : Function.Surjective q) (π : A → Module.End k V)
    (hsum : ∀ z : V, ∃ s : Finset A, ∑ α ∈ s, π α z = z) :
    ∃ (γ : Type w) (_ : Fintype γ) (v : γ → V) (shift : γ → A),
      Submodule.span R (Set.range fun j => q (π (shift j) (v j))) = ⊤ := by
  classical
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=R) (M:=N)
  choose u hu using fun i => hq (v i)
  choose S hS using fun i => hsum (u i)
  let γ := Σ i : Fin n, ↥(S i)
  refine ⟨γ,inferInstance,fun j => u j.1,fun j => j.2.val,?_⟩
  apply eq_top_iff.mpr
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have ez : ∑ j : ↥(S i), π j.val (u i) = u i :=
    (Finset.sum_attach (S i) (fun α => π α (u i))).trans (hS i)
  rw [← hu i,← ez,map_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨⟨i,j⟩,rfl⟩

end LeanK6.PeriodMaps.Selection

