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

public import LeanK6.TensorNorms.Filtrations.Action

public section

/-! # Matrix units and multiplicity projections for a split algebra -/

noncomputable section
namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField Module
open scoped Kronecker

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {t : Table ι} {x : Slot ι → K}
  {V W V' W' Z Z' : Type*}

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Each index records a simple label and a single component of
that simple. The dimension of its multiplicity space can be zero. -/
structure Packet (A : ι → Matrix V V K) (c : ι → I → I → K) where
  m : I → ℕ
  inc : ∀ i, Matrix V (Fin (m i)) K
  proj : ∀ i, Matrix (Fin (m i)) V K
  total : ∑ i, inc i * proj i = 1
  split : ∀ i, proj i * inc i = 1
  disjoint : ∀ i j, i ≠ j → proj i * inc j = 0
  entries : ∀ h i j a b, (proj i * A h * inc j) a b =
    if a.val = b.val then c h i j else 0

@[expose] def simpleTable (c : ι → I → I → K) (d : ι → J → J → K) : Set K :=
  insert 0 (Set.range fun p : (I × I) × (J × J) =>
    ∑ h, c h p.1.1 p.1.2 * d h p.2.1 p.2.2)

theorem simpleTable_finite (c : ι → I → I → K) (d : ι → J → J → K) :
    (simpleTable c d).Finite := (Set.finite_range _).insert _

variable {c : ι → I → I → K} {d : ι → J → J → K}

theorem cross_entries (A : Coaction x V) (B : Action t K W)
    (R : Packet A.mat c) (S : Packet B.mat d) (i j : I) (k l : J) (a b) :
    ((S.proj k ⊗ₖ R.proj i) * cross A B * (R.inc j ⊗ₖ S.inc l)) a b ∈ simpleTable c d := by
  rw [sandwich, Matrix.sum_apply]
  simp only [swapped,Matrix.of_apply,R.entries,S.entries]
  by_cases h : a.2.val = b.1.val
  · by_cases e : a.1.val = b.2.val
    · simp only [ite_eq_left h,ite_eq_left e]
      exact Set.mem_insert_of_mem _ ⟨((i,j),(k,l)),rfl⟩
    · simp [e,simpleTable]
  · simp [h,simpleTable]

/-- The matrix of a projection splits over the field. The rank-zero
case is included. The multiplicity basis is chosen once per projector. -/
structure Cut (E : Matrix V V K) where
  rank : ℕ
  i : Matrix V (Fin rank) K
  p : Matrix (Fin rank) V K
  ip : i * p = E
  pi : p * i = 1

@[expose] def cut (E : Matrix V V K) (he : E * E = E) : Cut E := by
  let f := E.mulVecLin
  let S := LinearMap.range f
  let e := (Module.finBasis K S).equivFun
  let a := S.subtype.comp e.symm.toLinearMap
  let b := e.toLinearMap.comp f.rangeRestrict
  have h : f.comp f = f := by
    change E.mulVecLin.comp E.mulVecLin = E.mulVecLin
    rw [← Matrix.mulVecLin_mul,he]
  have hab : a.comp b = f := by
    apply LinearMap.ext
    intro v
    simp only [a,b,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    rfl
  have hba : b.comp a = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change e (f.rangeRestrict (e.symm v : S)) = v
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    obtain ⟨z,hz⟩ := (e.symm v).property
    change f ↑(e.symm v) = ↑(e.symm v)
    rw [← hz]
    exact LinearMap.congr_fun h z
  refine ⟨finrank K S,a.toMatrix',b.toMatrix',?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hab]
    exact Matrix.toMatrix'_mulVecLin E
  · rw [← LinearMap.toMatrix'_comp,hba,LinearMap.toMatrix'_id]

omit [DecidableEq V] in
theorem Cut.contract {E : Matrix V V K} (C : Cut E) : C.p * E * C.i = 1 := by
  have t := congrArg (fun M => C.p * M * C.i) C.ip
  change C.p * (C.i * C.p) * C.i = C.p * E * C.i at t
  rw [← Matrix.mul_assoc,C.pi,Matrix.one_mul,C.pi] at t
  exact t.symm

/-- The elementary idempotents need not all be nonzero in a given
representation. Splitting each once supplies all multiplicity bases. -/
structure Pieces (A : ι → Matrix V V K) (c : ι → I → I → K) (J : Type*) where
  tag : I → J
  E : J → Matrix V V K
  idem : ∀ j, E j * E j = E j
  i : I → Matrix V V K
  p : I → Matrix V V K
  total : ∑ a, i a * p a = 1
  lift : ∀ a, i a * E (tag a) = i a
  split : ∀ a, p a * i a = E (tag a)
  disjoint : ∀ a b, a ≠ b → p a * i b = 0
  sandwich : ∀ h a b, p a * A h * i b = c h a b • E (tag a)
  vanish : ∀ h a b, tag a ≠ tag b → c h a b = 0

variable {A : ι → Matrix V V K}

omit [Fintype ι] [Fintype J] in
theorem Pieces.entry (R : Pieces A c J) (h : ι) (a b : I)
    (cuts : ∀ j, Cut (R.E j)) (i : Fin (cuts (R.tag a)).rank)
    (j : Fin (cuts (R.tag b)).rank) :
    (((cuts (R.tag a)).p * R.p a) * A h * (R.i b * (cuts (R.tag b)).i)) i j =
      if i.val = j.val then c h a b else 0 := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (cuts _).p,
    Matrix.mul_assoc (cuts _).p,R.sandwich]
  have aux (s t : J) (e : s = t) (l : Fin (cuts s).rank) (r : Fin (cuts t).rank)
      (z : K) :
      ((cuts s).p * (z • R.E s) * (cuts t).i) l r = if l.val = r.val then z else 0 := by
    subst t
    rw [Matrix.mul_smul,Matrix.smul_mul,(cuts s).contract]
    simp [Matrix.smul_apply,Matrix.one_apply,Fin.val_inj]
  by_cases e : R.tag a = R.tag b
  · exact aux _ _ e i j _
  · simp [R.vanish h a b e]

@[expose] def Pieces.packet (R : Pieces A c J) : Packet A c := by
  let D := fun a => cut (R.E a) (R.idem a)
  refine ⟨fun a => (D (R.tag a)).rank,fun a => R.i a * (D (R.tag a)).i,
    fun a => (D (R.tag a)).p * R.p a,?_,?_,?_,fun h a b => R.entry h a b D⟩
  · rw [← R.total]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (R.i a) (D _).i,(D _).ip,R.lift]
  · intro a
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (D _).p,R.split,(D _).contract]
  · intro a b hab
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (D _).p,R.disjoint a b hab,
      Matrix.mul_zero,Matrix.zero_mul]

end LeanK6.Power.Half

namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField Module
open scoped Kronecker

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ}
  {V : Type*} [Fintype V] [DecidableEq V]

abbrev Atom (d : Fin n → ℕ) := Σ i, Fin (d i)

@[expose] def atomCoeff (K : Type*) [Field K] (h : BlockIx d) (r s : Atom d) : K :=
  if r = ⟨h.1,h.2.1⟩ ∧ s = ⟨h.1,h.2.2⟩ then 1 else 0

theorem Action.same (R : Action (matrixTable d) K V) (i : Fin n) (a b c e : Fin (d i)) :
    R.mat ⟨i,a,b⟩ * R.mat ⟨i,c,e⟩ = if b = c then R.mat ⟨i,a,e⟩ else 0 := by
  rw [R.mul,Fintype.sum_sigma]
  by_cases h : b = c
  · subst c
    rw [Fintype.sum_eq_single i]
    · simp only [Fintype.sum_prod_type,matrixTable,Fin.val_inj,true_and,Nat.cast_ite,
        Nat.cast_one,Nat.cast_zero,ite_smul,one_smul,zero_smul]
      rw [Fintype.sum_eq_single a]
      · simp
      · intro j hj
        simp [hj.symm]
    · intro j hj
      simp [matrixTable,hj.symm]
  · simp [matrixTable,Fin.val_inj,h]

theorem Action.diff (R : Action (matrixTable d) K V) (i j : Fin n)
    (h : i ≠ j) (a b : Fin (d i)) (c e : Fin (d j)) :
    R.mat ⟨i,a,b⟩ * R.mat ⟨j,c,e⟩ = 0 := by
  rw [R.mul]
  simp [matrixTable,h]

theorem Action.diag (R : Action (matrixTable d) K V) :
    (∑ a : Atom d, R.mat ⟨a.1,a.2,a.2⟩) = 1 := by
  have h := R.unit
  rw [Fintype.sum_sigma] at h ⊢
  simpa only [Fintype.sum_prod_type,matrixTable,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using h

variable [∀ j, NeZero (d j)]

@[expose, implicit_reducible] def Action.pieces (R : Action (matrixTable d) K V) :
    Pieces R.mat (atomCoeff K) (Fin n) where
  tag z := z.1
  E i := R.mat ⟨i,0,0⟩
  idem i := by simp [R.same]
  i z := R.mat ⟨z.1,z.2,0⟩
  p z := R.mat ⟨z.1,0,z.2⟩
  total := by simp only [R.same,ite_true]; exact R.diag
  lift a := by simp [R.same]
  split a := by simp [R.same]
  disjoint := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases he : i = j
    · subst j
      have hu : a ≠ b := fun e => h (by rw [e])
      simp [R.same,hu]
    · exact R.diff _ _ he _ _ _ _
  sandwich := by
    rintro ⟨i,a,b⟩ ⟨j,r⟩ ⟨k,s⟩
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        by_cases he : r = a
        · subst r
          simp [R.same,atomCoeff,eq_comm]
        · simp [R.same,atomCoeff,he]
      · rw [Matrix.mul_assoc,R.diff i k (Ne.symm hk),Matrix.mul_zero]
        have ne : (⟨k,s⟩ : Atom d) ≠ ⟨i,b⟩ := fun e => hk (congrArg Sigma.fst e)
        simp [atomCoeff,ne]
    · rw [R.diff j i hj,Matrix.zero_mul]
      have ne : (⟨j,r⟩ : Atom d) ≠ ⟨i,a⟩ := fun e => hj (congrArg Sigma.fst e)
      simp [atomCoeff,ne]
  vanish := by
    intro h a b hab
    apply ite_eq_right
    rintro ⟨rfl,rfl⟩
    exact hab rfl

@[expose] def Action.packet (R : Action (matrixTable d) K V) : Packet R.mat (atomCoeff K) :=
  R.pieces.packet

end LeanK6.Power.Half
