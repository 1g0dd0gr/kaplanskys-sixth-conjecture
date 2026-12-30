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

public import LeanK6.TensorNorms.Filtrations.Cover
public import LeanK6.TensorNorms.Filtrations.TensorComparison
public import LeanK6.Algebra.Splittings.TracePerfect

@[expose] public section

/-!
# The fixed row contraction of §6.2

Write j_U(x) for the regular column and g₀ for 1 ⊗ 1 in its source G. On Hom(G,G ⊗ G)
use the functional z ↦ (λ ⊗ λ)(z g₀), λ(a) = tr(j_G(a)). The ordinary trace pairing
gives a single D : G ⊗ G → G representing it. Evaluation at g₀ and naturality of the
columns prove the row identity for every pair of H-intertwiners.
-/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500
namespace LeanK6.Flag.TensorSlots.Regular
open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open scoped TensorProduct Kronecker

attribute [local implicit_reducible] Double.Letter.tensor Double.Faithful.letter

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    (b : Basis ι K H) (hb : Fits b t)

structure Pairings (t : Table ι) (x : LeanK6.GroundField.Slot ι → K) where
  e : ∀ U V : Double.Letter.{0} t x, arrows V U ≃ₗ[K] Dual K (arrows U V)
  trace : ∀ U V f g, e U V f g = Matrix.trace (f.val * g.val)

def splitPairs [CharZero K] {n : ℕ} {d : Fin n → ℕ} {y : LeanK6.GroundField.Slot (BlockIx d) → K} :
    Pairings (matrixTable d) y where
  e U V := LeanK6.Power.Half.arrows.tracePerfect U.R V.R
  trace _ _ _ _ := rfl

namespace Cover
open Double.Faithful
local notation "G" => letter b hb
local notation "prod" => Double.Letter.tensor b hb (read_valid b hb)

variable {R S : Double.Letter.{0} t (read b)} (E : Pairings t (read b))

def lambda : Dual K ((G).V → K) :=
  (Matrix.traceLinearMap (G).V K K).comp ((arrows G G).subtype.comp (column b hb G))

def evaluate (V : Double.Letter.{0} t (read b)) :
    arrows G V →ₗ[K] (V.V → K) where
  toFun f := f.val *ᵥ point t K
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

theorem evaluate_column (V : Double.Letter.{0} t (read b)) (v : V.V → K) :
    evaluate b hb V (column b hb V v) = v := retract b hb V v

def testFunctional : Dual K (arrows G (prod G G)) :=
  (TensorProduct.dualDistrib K _ _ (lambda b hb ⊗ₜ[K] lambda b hb)).comp
    ((Cross.coord K (G).V (G).V).symm.toLinearMap.comp (evaluate b hb (prod G G)))

def contraction : arrows (prod G G) G :=
  (E.e G (prod G G)).symm (testFunctional b hb)

theorem represented (a c : (G).V → K) :
    Matrix.trace ((contraction b hb E).val *
      (column b hb (prod G G) (Cross.coord K (G).V (G).V (a ⊗ₜ[K] c))).val) =
      lambda b hb a * lambda b hb c := by
  rw [← E.trace G (prod G G),contraction,LinearEquiv.apply_symm_apply]
  let z := Cross.coord K (G).V (G).V (a ⊗ₜ[K] c)
  let L := TensorProduct.dualDistrib K ((G).V → K) ((G).V → K) (lambda b hb ⊗ₜ[K] lambda b hb)
  let e := (Cross.coord K (G).V (G).V).symm
  refine (congrArg (fun y => L (e y)) (evaluate_column b hb (prod G G) z)).trans ?_
  change L ((Cross.coord K (G).V (G).V).symm ((Cross.coord K (G).V (G).V) _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact TensorProduct.dualDistrib_apply _ _ _ _

theorem lambda_row (f : arrows R G) (v : R.V → K) :
    lambda b hb (f.val *ᵥ v) = E.e G R f (column b hb R v) := by
  rw [E.trace]
  change Matrix.trace (column b hb G (f.val *ᵥ v)).val = _
  rw [← natural]
  rfl

def rows (f : arrows R G) (g : arrows S G) : arrows (prod R S) G :=
  comp (contraction b hb E) (tensor b hb (read_valid b hb) f g)

theorem identity_pure (f : arrows R G) (g : arrows S G) (v : R.V → K) (z : S.V → K) :
    E.e G (prod R S) (rows b hb E f g) (column b hb (prod R S)
      (Cross.coord K R.V S.V (v ⊗ₜ[K] z))) =
      E.e G R f (column b hb R v) * E.e G S g (column b hb S z) := by
  rw [E.trace,← lambda_row,← lambda_row]
  let F := tensor b hb (read_valid b hb) f g
  let w := Cross.coord K R.V S.V (v ⊗ₜ[K] z)
  change Matrix.trace ((contraction b hb E).val * F.val * (column b hb (prod R S) w).val) = _
  rw [Matrix.mul_assoc]
  change Matrix.trace ((contraction b hb E).val * (comp F (column b hb (prod R S) w)).val) = _
  rw [natural]
  have he : F.val *ᵥ w = Cross.coord K _ _ ((f.val *ᵥ v) ⊗ₜ[K] (g.val *ᵥ z)) :=
    kronecker_vector f.val g.val v z
  rw [he,represented]

theorem identity (f : arrows R G) (g : arrows S G)
    (w : (R.V → K) ⊗[K] (S.V → K)) :
    E.e G (prod R S) (rows b hb E f g) (column b hb (prod R S) (Cross.coord K _ _ w)) =
      TensorProduct.dualDistrib K (R.V → K) (S.V → K)
        (LeanK6.Orthogonal.row (E.e G R) (column b hb R) f ⊗ₜ[K]
         LeanK6.Orthogonal.row (E.e G S) (column b hb S) g) w := by
  induction w using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]
  | tmul v z => rw [identity_pure,TensorProduct.dualDistrib_apply]; rfl

end Cover
end LeanK6.Flag.TensorSlots.Regular

end

/-! # Simple columns inside an arbitrary stable subspace of a split representation -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000
namespace LeanK6.Flag.TensorSlots.Regular.Channels
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half
open scoped Kronecker TensorProduct
variable {K V : Type} [Field K] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    [Fintype V] [DecidableEq V] (A : Action (matrixTable d) K V)
    (S : Submodule K (V → K)) (i : Fin n)

def Supported : Prop := ∀ h x, x ∈ S → A.mat h *ᵥ x ∈ S

def piece : Submodule K (V → K) :=
  S ⊓ LinearMap.ker ((A.mat ⟨i,0,0⟩).mulVecLin - LinearMap.id)

theorem fixed (z : piece A S i) : A.mat ⟨i,0,0⟩ *ᵥ z.val = z.val :=
  sub_eq_zero.mp (LinearMap.mem_ker.mp z.property.2)

theorem input (hs : Supported A S) (x : V → K) (hx : x ∈ S) (a : Fin (d i)) :
    (A.mat ⟨i,0,a⟩) *ᵥ x ∈ piece A S i := by
  refine ⟨hs _ x hx,LinearMap.mem_ker.mpr ?_⟩
  rw [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,A.same,ite_eq_left rfl]

def column : piece A S i →ₗ[K] ((Fin (d i) → K) →ₗ[K] (V → K)) where
  toFun z :=
    { toFun := fun u => ∑ a, u a • (A.mat ⟨i,a,0⟩ *ᵥ z.val)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,smul_smul] }
  map_add' := by
    intros; ext
    simp [Matrix.mulVec_add,smul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro u
    simp [Matrix.mulVec_smul,Finset.smul_sum,smul_smul,mul_comm]

theorem column_apply (z : piece A S i) (u : Fin (d i) → K) :
    column A S i z u = ∑ a, u a • (A.mat ⟨i,a,0⟩ *ᵥ z.val) := rfl

theorem single (z : piece A S i) (a : Fin (d i)) :
    column A S i z (Pi.single a 1) = A.mat ⟨i,a,0⟩ *ᵥ z.val := by
  simp [column_apply,Pi.single_apply,ite_smul]

theorem col_inj : Function.Injective (column A S i) := by
  intro x y h
  have hh := LinearMap.congr_fun h (Pi.single 0 1)
  rw [single,single,fixed,fixed] at hh
  exact Subtype.ext hh

theorem col_supported (hs : Supported A S) (z : piece A S i) (u : Fin (d i) → K) :
    column A S i z u ∈ S := by
  rw [column_apply]
  exact Submodule.sum_mem _ (fun a _ => S.smul_mem _ (hs _ _ z.property.1))

def act (f : Module.End K (Fin (d i) → K)) : Module.End K (V → K) :=
  (∑ a : Fin (d i), ∑ b : Fin (d i), LinearMap.toMatrix' f a b • A.mat ⟨i,a,b⟩).mulVecLin

omit [∀ i, NeZero (d i)] in
theorem act_apply (f : Module.End K (Fin (d i) → K)) (z : V → K) :
    act A i f z = ∑ a, ∑ b, LinearMap.toMatrix' f a b • (A.mat ⟨i,a,b⟩ *ᵥ z) := by
  simp only [act,Matrix.mulVecLin_apply,Matrix.sum_mulVec,Matrix.smul_mulVec]

theorem col_act (z : piece A S i) (u : Fin (d i) → K)
    (f : Module.End K (Fin (d i) → K)) :
    act A i f (column A S i z u) = column A S i z (f u) := by
  have h (a b c : Fin (d i)) :
      (if b = c then A.mat ⟨i,a,0⟩ else 0) *ᵥ z.val =
      if b = c then A.mat ⟨i,a,0⟩ *ᵥ z.val else 0 := by split <;> simp
  rw [act_apply]
  simp only [column_apply,
    Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_mulVec,A.same,h,
    smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_smul]
  conv_rhs => arg 2; ext a; rw [← LinearMap.toMatrix'_mulVec f u,Matrix.mulVec,dotProduct,
    Finset.sum_smul]

theorem separate (j : Fin n) (h : i ≠ j) (z : piece A S j) (u : Fin (d j) → K) :
    act A i LinearMap.id (column A S j z u) = 0 := by
  rw [act_apply]
  simp only [column_apply,
    Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_mulVec,A.diff i j h,Matrix.zero_mulVec,
    smul_zero,Finset.sum_const_zero]

end LeanK6.Flag.TensorSlots.Regular.Channels

end

/-! # A single faithful word supplies onto maps to every simple type -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000
namespace LeanK6.Flag.TensorSlots.Regular.Channels
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half
open scoped Kronecker TensorProduct
variable {K V : Type} [Field K] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    [Fintype V] [DecidableEq V] (A : Action (matrixTable d) K V)
    (S : Submodule K (V → K)) (i : Fin n)

def row (l : Dual K (V → K)) : (V → K) →ₗ[K] (Fin (d i) → K) :=
  LinearMap.pi (fun a => l.comp (A.mat ⟨i,0,a⟩).mulVecLin)

theorem row_apply (l : Dual K (V → K)) (z : V → K) (a : Fin (d i)) :
    row A i l z a = l (A.mat ⟨i,0,a⟩ *ᵥ z) := rfl

theorem cover (hn : A.mat ⟨i,0,0⟩ ≠ 0) :
    ∃ l, Function.Surjective (row A i l) := by
  obtain ⟨a,b,h⟩ : ∃ a b, A.mat ⟨i,0,0⟩ a b ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  let l := (A.mat ⟨i,0,0⟩ a b)⁻¹ • (LinearMap.proj a : Dual K (V → K))
  let v : V → K := Pi.single b 1
  have h₁ : l (A.mat ⟨i,0,0⟩ *ᵥ v) = 1 := by
    simp [l,v,h]
  refine ⟨l,?_⟩
  intro y
  refine ⟨∑ r, y r • (A.mat ⟨i,r,0⟩ *ᵥ v),?_⟩
  ext j
  rw [row_apply,Matrix.mulVec_sum,map_sum]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,A.same,ite_eq_left rfl,map_smul,h₁,smul_eq_mul,mul_one]
  · intro r hr hne
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,A.same,ite_eq_right hne.symm,Matrix.zero_mulVec,
      smul_zero,map_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem row_same (l : Dual K (V → K)) (z : V → K) (a b : Fin (d i)) :
    row A i l (A.mat ⟨i,a,b⟩ *ᵥ z) = Pi.single a (row A i l z b) := by
  ext j
  rw [row_apply,Matrix.mulVec_mulVec,A.same,Pi.single_apply,row_apply]
  split <;> simp

theorem row_diff (j : Fin n) (h : i ≠ j) (l : Dual K (V → K))
    (z : V → K) (a b : Fin (d j)) : row A i l (A.mat ⟨j,a,b⟩ *ᵥ z) = 0 := by
  ext r
  rw [row_apply,Matrix.mulVec_mulVec,A.diff i j h,Matrix.zero_mulVec,map_zero]
  rfl

theorem row_act (l : Dual K (V → K)) (f : Module.End K (Fin (d i) → K)) (z : V → K) :
    row A i l (act A i f z) = f (row A i l z) := by
  rw [act_apply]
  conv_rhs => rw [← LinearMap.toMatrix'_mulVec f]
  ext r
  simp [map_sum,row_same,Pi.single_apply,Matrix.mulVec,dotProduct]

variable {W : Type} [Fintype W] [DecidableEq W] (B : Action (matrixTable d) K W)
    (l : Dual K (W → K))

theorem col_intertwine (z : piece A S i) (h : BlockIx d) (v : W → K) :
    column A S i z (row B i l (B.mat h *ᵥ v)) =
      A.mat h *ᵥ column A S i z (row B i l v) := by
  rcases h with ⟨j,a,b⟩
  by_cases e : i = j
  · subst j
    rw [row_same,column_apply,column_apply,Matrix.mulVec_sum]
    have unit (r : Fin (d i)) :
        (if b = r then A.mat ⟨i,a,0⟩ else 0) *ᵥ z.val =
        if b = r then A.mat ⟨i,a,0⟩ *ᵥ z.val else 0 := by split <;> simp
    simp [Pi.single_apply,ite_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,A.same,unit]
  · rw [row_diff B i j e,map_zero,column_apply,Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,A.diff j i (Ne.symm e),
      Matrix.zero_mulVec,smul_zero,Finset.sum_const_zero]

abbrev hom (A : Action (matrixTable d) K V) (B : Action (matrixTable d) K W) :=
  LeanK6.Power.Half.arrows A B

def includeSimple : piece A S i →ₗ[K] hom B A :=
  ((LinearMap.toMatrix' (R := K)).toLinearMap.comp
    ((LinearMap.lcomp K _ (row B i l)).comp (column A S i))).codRestrict _ (by
    intro z h
    apply Matrix.ext_of_mulVec_single
    intro j
    exact (by
      change (LinearMap.toMatrix' ((column A S i z).comp (row B i l)) * B.mat h) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      simp only [LinearEquiv.coe_toLinearMap,
        LinearMap.lcomp_apply,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply]
      exact col_intertwine A S i B l z h _))

theorem commute (y : hom A B) (f : Module.End K (Fin (d i) → K)) (v : V → K) :
    row B i l (y.val *ᵥ act A i f v) = f (row B i l (y.val *ᵥ v)) := by
  rw [← row_act B,act_apply,act_apply,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    show ∀ h, y.val * A.mat h = B.mat h * y.val from y.property]

end LeanK6.Flag.TensorSlots.Regular.Channels

end
