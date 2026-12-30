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

public import LeanK6.Rigidity.PeriodMaps.MultiplicityInequality
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 5700

/-! A dimension estimate for a semisimple algebra acting on a finite-dimensional
space.  All intertwiner dimensions are taken over the ground field.  Schur's
lemma compares simple factors without choosing a splitting field. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Orbit
open Module LinearMap

variable (k : Type*) [Field k] {S : Type*} [Ring S] [Algebra k S]
  {E F E' F' : Type*}
  [AddCommGroup E] [Module k E] [Module S E] [IsScalarTower k S E]
  [AddCommGroup F] [Module k F] [Module S F] [IsScalarTower k S F]
  [AddCommGroup E'] [Module k E'] [Module S E'] [IsScalarTower k S E']
  [AddCommGroup F'] [Module k F'] [Module S F'] [IsScalarTower k S F']

private def interCongr (e : E ≃ₗ[S] E') (f : F ≃ₗ[S] F') :
    (E →ₗ[S] F) ≃ₗ[k] (E' →ₗ[S] F') where
  __ := e.arrowCongrAddEquiv f
  map_smul' r x := by
    ext z
    exact map_smul (f.restrictScalars k) r (x (e.symm z))

variable {I J : Type*} [Fintype I] [Fintype J]
  (A : I → Type*) (B : J → Type*)
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, Module S (A i)]
  [∀ i, IsScalarTower k S (A i)]
  [∀ j, AddCommGroup (B j)] [∀ j, Module k (B j)] [∀ j, Module S (B j)]
  [∀ j, IsScalarTower k S (B j)]

private def interBlocks [DecidableEq I] :
    ((∀ i, A i) →ₗ[S] ∀ j, B j) ≃ₗ[k] (∀ i j, A i →ₗ[S] B j) where
  toFun f i j := (proj j).comp (f.comp (single S A i))
  invFun a := LinearMap.pi fun j => ∑ i, (a i j).comp (proj i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply LinearMap.ext
    intro x
    funext j
    change (∑ i, ((proj j).comp (f.comp (single S A i))).comp (proj i)) x = _
    rw [LinearMap.sum_apply]
    change (∑ i, ((proj j).comp f) (Pi.single i (x i))) = _
    rw [← map_sum]
    have eq : (∑ i, Pi.single i (x i)) = x := by ext; simp
    rw [eq]
    rfl
  right_inv a := by
    funext i j
    ext x
    change (∑ t, (a t j).comp (proj t)) (Pi.single i x) = _
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro t _ ht
      simp [Pi.single_eq_of_ne ht]
    · simp

private theorem rank_inter
    [∀ i, Module.Finite k (A i)] [∀ j, Module.Finite k (B j)]
    (e : E ≃ₗ[S] (∀ i, A i)) (f : F ≃ₗ[S] (∀ j, B j)) :
    finrank k (E →ₗ[S] F) = ∑ i, ∑ j, finrank k (A i →ₗ[S] B j) := by
  classical
  haveI (i : I) (j : J) : Module.Finite k (A i →ₗ[S] B j) := by
    let L := LinearMap.restrictScalarsₗ (R:=k) (S:=S) (R₁:=k) (M:=A i) (N:=B j)
    exact Module.Finite.of_injective L fun f g h => LinearMap.ext fun x => DFunLike.congr_fun h x
  rw [((interCongr k e f).trans (interBlocks k A B)).finrank_eq]
  simp only [finrank_pi_fintype]

theorem intertwiner_bound [Module.Finite k E] [Module.Finite k F]
    [IsSemisimpleModule S E] [IsSemisimpleModule S F] :
    finrank k (E →ₗ[S] F) ^ 2 ≤ finrank k (E →ₗ[S] E) * finrank k (F →ₗ[S] F) := by
  classical
  haveI : Module.Finite S E := Module.Finite.of_restrictScalars_finite k _ _
  haveI : Module.Finite S F := Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨m, A, ea, hA⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp S E
  obtain ⟨n, B, eb, hB⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp S F
  let e : E ≃ₗ[S] (∀ i, A i) := ea.trans DFinsupp.linearEquivFunOnFintype
  let f : F ≃ₗ[S] (∀ j, B j) := eb.trans DFinsupp.linearEquivFunOnFintype
  haveI (i : Fin m) : Module.Finite k (A i) :=
    Module.Finite.of_injective ((A i).subtype.restrictScalars k) (A i).subtype_injective
  haveI (j : Fin n) : Module.Finite k (B j) :=
    Module.Finite.of_injective ((B j).subtype.restrictScalars k) (B j).subtype_injective
  rw [rank_inter k (fun i => ↥(A i)) (fun j => ↥(B j)) e f,
    rank_inter k (fun i => ↥(A i)) (fun j => ↥(A j)) e e,
    rank_inter k (fun i => ↥(B i)) (fun j => ↥(B j)) f f]
  have hs : (∑ i, ∑ j, finrank k (A i →ₗ[S] A j)) =
      ∑ j, ∑ i, finrank k (A i →ₗ[S] A j) := Finset.sum_comm
  rw [hs]
  apply multiplicity_squares
  intro i j hij
  haveI := hA i
  haveI := hB j
  haveI : Nontrivial (A i →ₗ[S] B j) :=
    Module.nontrivial_of_finrank_pos (R:=k) (Nat.pos_of_ne_zero hij)
  obtain ⟨u, hu⟩ := exists_ne (0 : A i →ₗ[S] B j)
  let a := LinearEquiv.ofBijective u (LinearMap.bijective_of_ne_zero hu)
  constructor
  · exact Finset.sum_congr rfl fun t _ =>
      (interCongr k (LinearEquiv.refl S (A t)) a).finrank_eq
  · exact Finset.sum_congr rfl fun t _ =>
      (interCongr k a (LinearEquiv.refl S (B t))).finrank_eq

theorem commutant_bound [IsSemisimpleRing S] [Module.Finite k S] [Module.Finite k E] :
    finrank k E ^ 2 ≤ finrank k S * finrank k (E →ₗ[S] E) := by
  have h := intertwiner_bound k (S:=S) (E:=S) (F:=E)
  rwa [(LinearMap.ringLmapEquivSelf S k E).finrank_eq,
    (LinearMap.ringLmapEquivSelf S k S).finrank_eq] at h

end LeanK6.ColoredSpheres.Orbit
end
