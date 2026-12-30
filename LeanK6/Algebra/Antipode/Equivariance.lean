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

public import LeanK6.Algebra.Antipode.Invariance

public section

/-!
# Equivariance of the matrix of §7.2 under the two H-actions
-/

noncomputable section
namespace LeanK6.TraceBounds.Diagonal

open Module Coalgebra HopfAlgebra TensorProduct LeanK6.GroundField
open LeanK6.LocalBridge LeanK6.TracePairing
open scoped Kronecker

variable {K H V : Type*} [Field K] [Ring H] [HopfAlgebra K H] [AddCommGroup V] [Module K V]
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : H →ₐ[K] End K V)

local instance wordAdd : AddCommGroup (Word K V) := TensorProduct.addCommGroup

theorem move_matrix (e : Basis I K V) (a : End K V) (f : Dual K (Word K V))
    (hf : ∀ η v, f ((η.comp a) ⊗ₜ[K] v) = f (η ⊗ₜ[K] (a v)))
    (i j : I) :
    (∑ k, f (e.coord i ⊗ₜ[K] e k) * e.coord k (a (e j))) =
      ∑ k, e.coord i (a (e k)) * f (e.coord k ⊗ₜ[K] e j) := by
  have hv : a (e j) = ∑ k, e.coord k (a (e j)) • e k := (e.sum_repr _).symm
  have hd : (e.coord i).comp a = ∑ k, e.coord i (a (e k)) • e.coord k := by
    have hb (k : I) : e.dualBasis k = e.coord k := by
      ext v
      rw [Basis.dualBasis_apply,Basis.coord_apply]
    simpa only [Basis.dualBasis_repr,hb,LinearMap.comp_apply] using
      (e.dualBasis.sum_repr ((e.coord i).comp a)).symm
  have h := hf (e.coord i) (e j)
  rw [hd,hv] at h
  simp only [TensorProduct.tmul_sum,TensorProduct.sum_tmul,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,map_sum,map_smul,smul_eq_mul] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

@[expose] def concrete (e : Basis I K V) : Matrix (I × I) (I × I) K :=
  Matrix.of fun p q => tested ρ (e.coord p.1 ⊗ₜ[K] e q.1) (e.coord p.2 ⊗ₜ[K] e q.2)

theorem concrete_commutes (hs : Function.Involutive (antipode K (A := H)))
    (e : Basis I K V) (a b : H) :
    let T := concrete ρ e
    let A := LinearMap.toMatrix e e (ρ a)
    let B := LinearMap.toMatrix e e (ρ b)
    T * (A ⊗ₖ B) = (A ⊗ₖ B) * T := by
  intro T A B
  ext ⟨i,j⟩ ⟨u,v⟩
  have h₁ (l : I) : (∑ k, T (i,l) (k,v) * A k u) =
      ∑ k, A i k * T (k,l) (u,v) := by
    simp only [A,LinearMap.toMatrix_apply,← Basis.coord_apply]
    exact move_matrix e (ρ a) ((firstFunctional (wordAction ρ) (e.coord l ⊗ₜ[K] e v)).comp swapPair)
      (fun η y => move_left ρ hs a η y _) i u
  have h₂ (k : I) : (∑ l, T (i,j) (k,l) * B l v) =
      ∑ l, B j l * T (i,l) (k,v) := by
    simp only [B,LinearMap.toMatrix_apply,← Basis.coord_apply]
    exact move_matrix e (ρ b) (secondFunctional (wordAction ρ) (swapPair (e.coord i ⊗ₜ[K] e k)))
      (fun ξ y => move_right ρ hs b ξ y _) j v
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply]
  calc
    _ = ∑ k, (∑ l, T (i,j) (k,l) * B l v) * A k u := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ac_rfl
    _ = ∑ l, B j l * ∑ k, T (i,l) (k,v) * A k u := by
      simp only [h₂,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [h₁,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ac_rfl

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev table (b : Basis J K H) :=
  coordinates b Coalgebra.comul Coalgebra.counit (antipode K)

theorem trace_entry (b : Basis J K H) (η : Dual K V) (v : V) :
    invariantTrace ρ η v =
      Matrix.trace (coefficient (table b) (fun j => η (ρ (b j) v))) := by
  rw [invariantTrace,LinearMap.trace_eq_matrix_trace K b.dualBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, kernel_apply]
  have e : b.dualBasis j = b.coord j := by
    ext x
    rw [Basis.dualBasis_apply,Basis.coord_apply]
  rw [e]
  exact diagonalMap_entry ρ b η v i j

variable {n : ℕ} {d m : Fin n → ℕ}

theorem word_entry (b : Basis (BlockIx d) K H) (e : Basis (Coord d m) K V)
    (hρ : ∀ a, LinearMap.toMatrix e e (ρ (b a)) = rho K m a)
    (p q : Coord d m × Coord d m) (h : BlockIx d) :
    swapPair (e.coord p.1 ⊗ₜ[K] e q.1)
      (wordAction ρ (b h) (e.coord p.2 ⊗ₜ[K] e q.2)) =
    uAction m (table b) h (q.1,p.1) (p.2,q.2) := by
  have entry (a : BlockIx d) (i j : Coord d m) :
      e.coord i (ρ (b a) (e j)) = rho K m a i j := by
    rw [← hρ,LinearMap.toMatrix_apply, Basis.coord_apply]
  have dual (a : BlockIx d) :
      dualAction K H ρ (b a) (e.coord p.2) (e q.1) = first m (table b) a p.2 q.1 := by
    change e.coord p.2 (ρ (antipode K (b a)) (e q.1)) = _
    have hs : antipode K (b a) = ∑ c, GroundField.antipode (table b) a c • b c :=
      (b.sum_repr _).symm
    conv_lhs => rw [hs]
    simp only [first,map_sum,map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul,entry,Matrix.sum_apply,Matrix.smul_apply]
  have hc : Coalgebra.comul (R := K) (b h) = ∑ a, ∑ c,
      GroundField.comul (table b) h a c • (b a ⊗ₜ[K] b c) := by
    have hd := (b.tensorProduct b).sum_repr (Coalgebra.comul (R := K) (b h))
    rw [Fintype.sum_prod_type] at hd
    simp only [Basis.tensorProduct_apply] at hd
    exact hd.symm
  change swapPair _ (pairAction (dualAction K H ρ) ρ (Coalgebra.comul (b h)) _) = _
  rw [hc]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    pairAction_tmul,swap_apply,dual,entry,uAction,Matrix.sum_apply,
    Matrix.kronecker_apply,Matrix.transpose_apply,second,Matrix.smul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem bent_eq (b : Basis (BlockIx d) K H) (e : Basis (Coord d m) K V)
    (hρ : ∀ a, LinearMap.toMatrix e e (ρ (b a)) = rho K m a) :
    bent (diagonal m (table b)) = concrete ρ e := by
  ext p q
  rw [bent, Matrix.of_apply, diagonal_entry, concrete, Matrix.of_apply,tested,trace_entry _ b]
  simp only [word_entry ρ b e hρ]

theorem bent_commutes (b : Basis (BlockIx d) K H) (e : Basis (Coord d m) K V)
    (hρ : ∀ a, LinearMap.toMatrix e e (ρ (b a)) = rho K m a)
    (hs : Function.Involutive (antipode K (A := H))) (a c : BlockIx d) :
    let T := bent (diagonal m (table b))
    T * (rho K m a ⊗ₖ rho K m c) = (rho K m a ⊗ₖ rho K m c) * T := by
  rw [bent_eq ρ b e hρ,← hρ,← hρ]
  exact concrete_commutes ρ hs e (b a) (b c)

/-- Repeating the matrix-unit formula on the multiplicity spaces gives a representation of
H for arbitrary multiplicities. -/
@[expose] def rhoAlg (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d)) (m : Fin n → ℕ) :
    H →ₐ[K] Matrix (Coord d m) (Coord d m) K := by
  let F := b.constr K (rho K m)
  have coeff (x : H) : F x = ∑ a, b.coord a x • rho K m a := by
    have hx : x = ∑ a, b.coord a x • b a := (b.sum_repr _).symm
    conv_lhs => rw [hx]
    simp only [F,map_sum,map_smul,Basis.constr_basis]
  apply AlgHom.ofLinearMap F
  · rw [coeff]
    simp only [hb.1,rho_unit]
  · apply F.map_mul_iff.mpr
    refine b.ext fun a => b.ext fun c => ?_
    change F (b a * b c) = F (b a) * F (b c)
    rw [coeff]
    simp only [hb.2,F,Basis.constr_basis,rho_mul]

theorem bent_commutes_of_fits (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    (m : Fin n → ℕ) (hs : Function.Involutive (antipode K (A := H))) (a c : BlockIx d) :
    let T := bent (diagonal m (table b))
    T * (rho K m a ⊗ₖ rho K m c) = (rho K m a ⊗ₖ rho K m c) * T := by
  let e := Pi.basisFun K (Coord d m)
  let F := ((LinearMap.toMatrixAlgEquiv e).symm.toAlgHom).comp (rhoAlg b hb m)
  apply bent_commutes F b e _ hs a c
  intro h
  change LinearMap.toMatrixAlgEquiv e ((LinearMap.toMatrixAlgEquiv e).symm
    ((b.constr K (rho K m)) (b h))) = _
  rw [AlgEquiv.apply_symm_apply,Basis.constr_basis]

/-- The polynomial identity for S² is proved in
`LeanK6/Algebra/Antipode/Involutivity.lean`. -/
@[expose] def InvolutiveTable (x : Slot J → K) : Prop :=
  ∀ a c : J, (∑ z, GroundField.antipode x a z * GroundField.antipode x z c) =
    if a = c then 1 else 0

theorem involutive_of_table (b : Basis J K H) (hx : InvolutiveTable (table b)) :
    Function.Involutive (antipode K (A := H)) := by
  have he : (antipode K (A := H)).comp (antipode K) = LinearMap.id := by
    apply b.ext
    intro a
    apply b.ext_elem_iff.mpr
    intro c
    change b.coord c (antipode K (antipode K (b a))) = b.repr (b a) c
    have h : antipode K (b a) = ∑ z, b.coord z (antipode K (b a)) • b z :=
      (b.sum_repr _).symm
    rw [h, Basis.repr_self_apply]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact hx a c
  exact DFunLike.congr_fun he

theorem commutes_of_table (x : Slot (BlockIx d) → K) (hx : Valid (matrixTable d) x)
    (hs : InvolutiveTable x) (m : Fin n → ℕ) (a c : BlockIx d) :
    let T := bent (diagonal m x)
    T * (rho K m a ⊗ₖ rho K m c) = (rho K m a ⊗ₖ rho K m c) * T := by
  let e : SplitAlg K d ≃ₐ[K] SplitAlg K d := AlgEquiv.refl
  let b := splitBasis e
  have hfit : Fits b (matrixTable d) := split_fits e
  let := hopfOfTable b (matrixTable d) x hfit hx
  have hb : table b = x := coordinates_hopfOfTable b (matrixTable d) x hfit hx
  rw [← hb] at hs ⊢
  exact bent_commutes_of_fits b hfit m (involutive_of_table b hs) a c

theorem InvolutiveTable.map {L : Type*} [Field L] {x : Slot J → K}
    (h : InvolutiveTable x) (f : K →+* L) : InvolutiveTable (f ∘ x) := by
  intro a c
  simpa only [GroundField.antipode, Function.comp_apply,map_sum,map_mul,
    apply_ite f, map_one,map_zero] using congrArg f (h a c)

end LeanK6.TraceBounds.Diagonal
