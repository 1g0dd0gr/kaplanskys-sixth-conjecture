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

public import LeanK6.Divisibility.TensorProducts.Cover
public import LeanK6.Divisibility.TensorProducts.Simple
public import LeanK6.Divisibility.TensorProducts.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Exterior singletons and atomic decompositions. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {y : Slot (ι × ι) → K} {he : y = grid (read b) (cop (read b))}


open LeanK6.TraceBounds.Center

theorem perm_cancel (K : Type) [Field K] {A B : Type}
    [Fintype A] [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    perm K e * perm K e.symm = 1 := by
  ext i j
  rw [mul_perm_entry]
  simp [perm,Matrix.one_apply]

theorem perm_inverse (K : Type) [Field K] {A B : Type}
    [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    perm K e.symm * perm K e = 1 :=
  perm_cancel K e.symm

theorem maps_inverse {J : Type} [Fintype J] {d : Table J} {x : Slot J → K}
    {U V : Letter.{0} d x} {f : Matrix V.V U.V K} {g : Matrix U.V V.V K}
    (h : f ∈ Maps U V) (e₁ : g * f = 1) (e₂ : f * g = 1) : g ∈ Maps V U := by
  constructor
  · intro i
    calc
      _ = g * V.R.mat i * (f * g) := by rw [e₂, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_assoc,← Matrix.mul_assoc (V.R.mat i),← h.1 i,
                        ← Matrix.mul_assoc,← Matrix.mul_assoc,e₁,Matrix.one_mul]
  · intro i
    calc
      _ = g * V.A.mat i * (f * g) := by rw [e₂, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_assoc,← Matrix.mul_assoc (V.A.mat i),← h.2 i,
                        ← Matrix.mul_assoc,← Matrix.mul_assoc,e₁,Matrix.one_mul]

theorem maps_perm {J : Type} [Fintype J] {d : Table J} {x : Slot J → K}
    {U V : Letter.{0} d x} (e : U.V ≃ V.V)
    (r : ∀ i, U.R.mat i = (V.R.mat i).submatrix e e)
    (a : ∀ i, U.A.mat i = (V.A.mat i).submatrix e e) :
    perm K e ∈ Maps U V := by
  constructor
  · intro i
    ext k j
    rw [mul_perm_entry,perm_mul_entry,r i,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  · intro i
    ext k j
    rw [mul_perm_entry,perm_mul_entry,a i,Matrix.submatrix_apply,Equiv.apply_symm_apply]

namespace Cover
variable {U : Letter.{0} (times t t) y}

def one (X : Tile b hb)
    (c : Matrix U.V (X.out hs he).V K) (q : Matrix (X.out hs he).V U.V K)
    (hc : c ∈ Maps (X.out hs he) U) (hqc : q * c = 1) (hcq : c * q = 1) :
    Cover hb hs he U where
  I := Unit
  tile _ := X
  inc _ := c
  proj _ := q
  inc_mem _ := hc
  proj_mem _ := maps_inverse hc hqc hcq
  split _ := hqc
  off _ _ h := (h (Subsingleton.elim _ _)).elim
  total := by simpa using hcq

def singleton (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (he : y = grid (read b) (cop (read b))) (X : Tile b hb) : Cover hb hs he (X.out hs he) :=
  one X 1 1 (Maps.ident _) (Matrix.mul_one _) (Matrix.mul_one _)

variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {z : Slot (BlockIx d) → K} {G : Generators (times t t) y (matrixTable d)}
    (Γ : Block.Realizes.{0} G z)
    (B : Fin n → Tile b hb)
    (q : ∀ i, Fin (d i) ≃ ((B i).out hs he).V)
    (hq : ∀ i, perm K (q i) ∈ Maps (Γ.simpF i) ((B i).out hs he))

include hq in
def splitCover (U : Letter.{0} (times t t) y)
    (D : ∀ i, Cut ((Γ.actF U).pieces.E i)) : Cover hb hs he U where
  I := Labels (Γ.actF U) D
  tile i := B i.1
  inc i := col (Γ.actF U) D i * perm K (q i.1).symm
  proj i := perm K (q i.1) * row (Γ.actF U) D i
  inc_mem i := by
    refine Maps.comp ?_ (maps_inverse (hq i.1) (perm_inverse _ _) (perm_cancel _ _))
    rw [← Γ.columns]
    exact Split.col_mem _ _ _
  proj_mem i := by
    refine Maps.comp (hq i.1) ?_
    rw [← Γ.rows]
    exact Split.row_mem _ _ _
  split := by
    rintro ⟨i,a⟩
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (row _ _ _),row_col,ite_eq_left rfl,
      Matrix.one_mul,perm_cancel]
  off := by
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    have h0 : row (Γ.actF U) D ⟨i,a⟩ * col (Γ.actF U) D ⟨j,c⟩ = 0 := by
      by_cases k : i = j
      · subst j
        rw [row_col,ite_eq_right (fun k => h (by rw [k]))]
      · exact row_col_off _ _ _ _ k
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (row _ _ _),h0,Matrix.zero_mul,Matrix.mul_zero]
  total := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (Center.total (Γ.actF U) D)
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (perm K _),perm_inverse,Matrix.one_mul]

section
variable {HE : Type} [Ring HE] [HopfAlgebra K HE]
  {be : Basis (ι × ι) K HE} (hbe : Fits be (times t t))
  {hee : read be = grid (read b) (cop (read b))}
  (e : Presented t (read b) ≃ₐ[K] SplitAlg K d)
  {ze : Slot (BlockIx (tensorSizes d d)) → K}
  (γ : Block.Realizes.{0} (Block.gens (splitBasis e) (split_fits e) (universal t (read b))) z)
  (Δ : Block.Realizes.{0} (Block.gens (splitBasis (divided b hb hs be hbe hee e)) (split_fits (divided b hb hs be hbe hee e)) (universal (times t t) (read be))) ze)

def any (U : Letter.{0} (times t t) (read be)) : Cover hb hs hee U := by
  letI : ∀ k, NeZero (tensorSizes d d k) := tensorSizes_neZero d d
  have exist := components b hb hs be hbe hee e γ Δ
  choose u v σ hu hv using exist
  let B : Fin (n*n) → Tile b hb := fun i => ⟨_,_,.atom (γ.simpF (u i)),.atom (γ.simpF (v i))⟩
  have hσ (i : Fin (n*n)) : perm K (σ i) ∈ Maps (Δ.simpF i) ((B i).out hs hee) :=
    maps_perm _ (hu i) (hv i)
  exact splitCover Δ B σ hσ U (fun i => cut _ ((Δ.actF U).pieces.idem i))

end
end Cover
end LeanK6.TraceBounds.External
