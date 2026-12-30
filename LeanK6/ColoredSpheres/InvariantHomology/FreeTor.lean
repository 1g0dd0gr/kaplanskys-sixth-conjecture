/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Compare a finite free resolution with the bar resolution and compute the finiteness of Tor.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.FreeResolution

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.FreeResolution
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

open Divisibility.InvariantHomology.Outside
set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule

variable {T : Type v} [Ring T]
  {P Q : ℕ → Type v} [∀ n, AddCommGroup (P n)] [∀ n, Module T (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module T (Q n)]

/-- A chain map out of a projective resolution lifting a given map of augmentations. -/
theorem lift_chain [∀ n, Projective T (P (n+1))]
    (d : ∀ n, P (n+1) →ₗ[T] P n) (b : ∀ n, Q (n+1) →ₗ[T] Q n)
    (ep : ∀ n, range (d (n+1)) = ker (d n))
    (eq : ∀ n, range (b (n+1)) = ker (b n)) (onto : Function.Surjective (b 0))
    (u : P 0 →ₗ[T] Q 0) :
    ∃ f : ∀ n, P n →ₗ[T] Q n, f 0 = u ∧ ∀ n, (b n).comp (f (n+1)) = (f n).comp (d n) := by
  let F := fun i => { g : P i →ₗ[T] Q i // ∀ x, g (d i x) ∈ range (b i) }
  have go (i : ℕ) (g : F i) : ∃ h : F (i+1), (b i).comp h.val = g.val.comp (d i) := by
    obtain ⟨h,hh⟩ := lift_range (b i) (g.val.comp (d i)) g.property
    refine ⟨⟨h,fun x => ?_⟩,hh⟩
    rw [eq,mem_ker,← comp_apply,hh,comp_apply]
    have h0 : d i (d (i+1) x) = 0 := by
      rw [← mem_ker,← ep]
      exact mem_range_self _ _
    rw [h0,map_zero]
  choose step hstep using go
  let f : ∀ i, F i := Nat.rec (motive:=F) ⟨u,fun x => onto _⟩ step
  exact ⟨fun i => (f i).val,rfl,fun i => hstep i (f i)⟩

variable (k : Type u) (R U : Type v) [Field k] [CommRing R] [Algebra k T]
  [IsNoetherianRing R] [AddCommGroup U] [Module k U] [Module R U] [Module Tᵐᵒᵖ U]
  [SMulCommClass k R U] [SMulCommClass R Tᵐᵒᵖ U] [Module.Finite R U]

omit [IsNoetherianRing R] in
theorem finite_tens (M : Type v) [AddCommGroup M] [Module k M] [Module T M]
    [IsScalarTower k T M] [Module.Finite T M] : Module.Finite R (Tens k T U M) := by
  have fg : (range (LinearMap.id : M →ₗ[T] M)).FG := by
    rw [range_id]
    exact Module.finite_def.mp inferInstance
  have hf := fg_tens k R U _ fg
  have h : tensR k R U (LinearMap.id : M →ₗ[T] M) = LinearMap.id :=
    LinearMap.ext fun z => LinearMap.congr_fun (tens_id k U) z
  rw [h,range_id] at hf
  exact Module.finite_def.mpr hf

theorem finite_tor [IsNoetherianRing T] [∀ n, Projective T (Q (n+1))]
    [∀ n, Module k (Q n)] [∀ n, IsScalarTower k T (Q n)]
    (b : ∀ n, Q (n+1) →ₗ[T] Q n)
    (eq : ∀ n, range (b (n+1)) = ker (b n)) (onto : Function.Surjective (b 0))
    (fin : (⊤ : Submodule T (Q 0)).FG) (n : ℕ) :
    Module.Finite R (homolog k R U b n) := by
  have : Module.Finite T (Q 0) := Module.finite_def.mpr fin
  let X : Term T := ⟨Q 0⟩
  let V := fun i => (X.cell i).V
  let : ∀ i, Module k (V i) := fun i => Module.compHom (V i) (algebraMap k T)
  let : ∀ i, IsScalarTower k T (V i) := fun i =>
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : ∀ i, Projective T (V (i+1)) := X.cell_projective
  obtain ⟨f,h0,hf⟩ := lift_chain (P:=V) X.diff b X.diff_exact eq onto LinearMap.id
  have : Module.Finite R (Tens k T U (V (n+1))) := finite_tens k R U (V (n+1))
  have : Module.Finite R (cyR (Q:=V) k R U X.diff n) := by
    apply Module.Finite.of_injective (cyR (Q:=V) k R U X.diff n).subtype
    exact Submodule.subtype_injective _
  have : Module.Finite R (homolog (Q:=V) k R U X.diff n) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  exact Module.Finite.of_surjective _ (Resolution.surjective (P:=V) X.diff b f hf
    X.diff_onto X.diff_exact eq k R U ⟨LinearMap.id,by rw [h0,LinearMap.id_comp]⟩ n)

/-- Finiteness of the Hochschild cokernel, using the resolution above. -/
theorem finite_coker (k : Type u) (R B : Type v) [Field k] [CommRing R] [Ring B]
    [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [Algebra.FiniteType k R] [Module.Finite R B] (n : ℕ) :
    Module.Finite R ((targetHH k R B n) ⧸ range (centralMap k R B n)) := by
  have := Algebra.FiniteType.isNoetherianRing k R
  have := envNoetherian k R B
  have : Module.Finite R (targetHH k R B n) :=
    finite_tor k R B (differential k B) (exact_term k B) (aug_onto k B) (augFG k B) n
  exact Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)

end Divisibility.InvariantHomology.FreeResolution
