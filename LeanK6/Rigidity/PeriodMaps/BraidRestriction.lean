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

public import LeanK6.Rigidity.PeriodMaps.PermutationImage
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace LeanK6.ColoredSpheres.Orbit
open Module TensorProduct
open scoped Classical

variable {k B D I : Type*} [Field k] [Ring B] [Algebra k B] [Fintype D] [Fintype I]

def over (B : Type*) [Ring B] [Algebra k B] :
    End k (D → k) →ₐ[k] End k (D → B) :=
  (LinearEquiv.conjAlgEquiv k (piScalarRight k k B D)).toAlgHom.comp
    (Module.End.lTensorAlgHom k (D → k) B)

theorem over_pure (R : End k (D → k)) (v : D → k) (b : B) :
    over B R (fun d => v d • b) = fun d => R v d • b := by
  have h (w : D → k) : (fun d => w d • b) = piScalarRight k k B D (b ⊗ₜ[k] w) := by
    rw [piScalarRight_apply, piScalarRightHom_tmul]
  rw [h, h, over, AlgHom.comp_apply]
  change piScalarRight k k B D (R.lTensor B ((piScalarRight k k B D).symm _)) = _
  rw [LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul]

theorem over_probe (R : End k (D → k)) (φ : B →ₗ[k] k) (v : D → B) (d : D) :
    φ (over B R v d) = R (φ ∘ v) d := by
  obtain ⟨z,rfl⟩ := (piScalarRight k k B D).surjective v
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, Function.comp_def] at hx hy ⊢
    rw [hx, hy]
    exact (congrFun (map_add R _ _) d).symm
  | tmul b w =>
    rw [piScalarRight_apply, piScalarRightHom_tmul, over_pure, map_smul]
    have h : (φ ∘ fun i => w i • b) = φ b • w := by
      ext i
      simp [mul_comm]
    rw [h, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem probe_ext {x y : B} (h : ∀ φ : B →ₗ[k] k, φ x = φ y) : x = y := by
  by_contra he
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (sub_ne_zero.mpr he)
  rw [map_sub, h, sub_self] at hφ
  exact zero_ne_one hφ

theorem over_injective [Nontrivial B] : Function.Injective
    (over B : End k (D → k) →ₐ[k] End k (D → B)) := by
  intro R S h
  apply LinearMap.ext
  intro v
  have e := congrArg (fun T : End k (D → B) => T (fun d => v d • 1)) h
  rw [over_pure, over_pure] at e
  exact funext fun d => smul_left_injective k (one_ne_zero : (1:B) ≠ 0) (congrFun e d)

def Restricts (U : (I → B) →ₗ[k] (D → B)) (R : End k (D → k)) (P : End k (I → k)) : Prop :=
  ∀ v, over B R (U v) = U (over B P v)

namespace Restricts

variable {U : (I → B) →ₗ[k] (D → B)} {R S : End k (D → k)} {P Q : End k (I → k)}

theorem unique [Nontrivial B] (hU : Function.Injective U) (hp : Restricts U R P)
    (hq : Restricts U R Q) : P = Q :=
  over_injective (B := B) (LinearMap.ext fun v => hU ((hp v).symm.trans (hq v)))

theorem add (hp : Restricts U R P) (hq : Restricts U S Q) : Restricts U (R + S) (P + Q) := by
  intro v
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]

theorem mul (hp : Restricts U R P) (hq : Restricts U S Q) : Restricts U (R * S) (P * Q) := by
  intro v
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hq, hp]

theorem scalar (U : (I → B) →ₗ[k] (D → B)) (a : k) :
    Restricts U (algebraMap k _ a) (algebraMap k _ a) := by
  intro v
  rw [AlgHom.commutes, AlgHom.commutes]
  exact (map_smul U a v).symm

end Restricts


variable {ι : Type*} {m : ℕ}

theorem restrict_adjoin [Nontrivial B] (U : (I → B) →ₗ[k] (D → B))
    (hU : Function.Injective U) (g : ι → End k (D → k))
    (C : Subalgebra k (End k (I → k)))
    (hg : ∀ i, ∃ P : C, Restricts U (g i) P.val) :
    ∃ π : (Algebra.adjoin k (Set.range g)) →ₐ[k] C,
      ∀ R, Restricts U R.val (π R).val := by
  have h (R : Algebra.adjoin k (Set.range g)) : ∃ P : C, Restricts U R.val P.val := by
    obtain ⟨R,hR⟩ := R
    change ∃ P : C, Restricts U R P.val
    induction hR using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hg i
    | algebraMap a => exact ⟨algebraMap k C a, Restricts.scalar U a⟩
    | add R S _ _ hr hs =>
      obtain ⟨P,hp⟩ := hr
      obtain ⟨Q,hq⟩ := hs
      exact ⟨P+Q, hp.add hq⟩
    | mul R S _ _ hr hs =>
      obtain ⟨P,hp⟩ := hr
      obtain ⟨Q,hq⟩ := hs
      exact ⟨P*Q, hp.mul hq⟩
  choose π hp using h
  have uniq (R : Algebra.adjoin k (Set.range g)) (P : C) (hP : Restricts U R.val P.val) :
      π R = P := Subtype.ext ((hp R).unique hU hP)
  have hsc (a : k) : π (algebraMap k _ a) = algebraMap k _ a :=
    uniq _ _ (Restricts.scalar U a)
  exact ⟨{
    toFun := π
    map_zero' := by simpa using hsc 0
    map_one' := by simpa using hsc 1
    map_add' R S := uniq _ _ ((hp R).add (hp S))
    map_mul' R S := uniq _ _ ((hp R).mul (hp S))
    commutes' := hsc
  }, hp⟩

theorem permutation_quotient [Nontrivial B] (U : (Words I m → B) →ₗ[k] (D → B))
    (hU : Function.Injective U) (g : ι → End k (D → k))
    (σ : ι → Equiv.Perm (Fin m)) (hσ : Submonoid.closure (Set.range σ) = ⊤)
    (hg : ∀ i, Restricts U (g i) (place k I m (σ i))) :
    ∃ π : (Algebra.adjoin k (Set.range g)) →ₐ[k] placeImage k I m,
      Function.Surjective π ∧ (∀ R, Restricts U R.val (π R).val) ∧
      ∀ i, (π ⟨g i, Algebra.subset_adjoin (Set.mem_range_self i)⟩).val = place k I m (σ i) := by
  obtain ⟨π,hπ⟩ := restrict_adjoin U hU g (placeImage k I m)
    (fun i => ⟨⟨_, place_mem k I m (σ i)⟩, hg i⟩)
  have gen (i : ι) : (π ⟨g i, Algebra.subset_adjoin (Set.mem_range_self i)⟩).val =
      place k I m (σ i) := (hπ _).unique hU (hg i)
  refine ⟨π, ?_, hπ, gen⟩
  let A := ((placeImage k I m).val.comp π).range
  have perm_mem (τ : Equiv.Perm (Fin m)) : place k I m τ ∈ A := by
    have ht : τ ∈ Submonoid.closure (Set.range σ) := by rw [hσ]; trivial
    induction ht using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨⟨g i, Algebra.subset_adjoin (Set.mem_range_self i)⟩, gen i⟩
    | one => rw [map_one]; exact A.one_mem
    | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy
  intro P
  obtain ⟨R,hR⟩ := (show P.val ∈ A from place_span k I m A.toSubmodule perm_mem P.property)
  exact ⟨R, Subtype.ext hR⟩

end LeanK6.ColoredSpheres.Orbit
end
