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

public import LeanK6.TensorNorms.Filtrations.TensorCut

@[expose] public section

/-!
# Coevaluation in the two ordered cuts

The coefficient calculation is valid over any field, without a
dimension denominator. For q : P → B with B nonzero, insertion of
coev_P into L ⊗ R is injective modulo the left kernel and vanishes
after also killing the image of q* on the right. The two outer
spaces are arbitrary. No assumption on the size of the characteristic
relative to the dimension of B is needed.
-/

noncomputable section
namespace LeanK6.Flag.Coev
open LeanK6.Flag.TensorCut Module
open scoped TensorProduct

variable {K : Type} [Field K] {P B L R : Type}
variable [AddCommGroup P] [Module K P] [AddCommGroup B] [Module K B]
variable [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- Chosen vector-space models of the duals. The exterior factors
and the bases are independent of these isomorphisms. -/
variable {P' B' : Type} [AddCommGroup P'] [Module K P'] [AddCommGroup B'] [Module K B']
variable (uP : Dual K P ≃ₗ[K] P') (uB : Dual K B ≃ₗ[K] B')
def insert (b : Basis ι K P) (L R : Type)
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :
    L ⊗[K] R →ₗ[K] (L ⊗[K] P) ⊗[K] (P' ⊗[K] R) :=
  ∑ j, TensorProduct.map
    ((TensorProduct.mk K L P).flip (b j)) (TensorProduct.mk K P' R (uP (b.dualBasis j)))

theorem insert_pure (b : Basis ι K P) (x : L) (y : R) :
    insert uP b L R (x ⊗ₜ[K] y) =
      ∑ j, (x ⊗ₜ[K] b j) ⊗ₜ[K] (uP (b.dualBasis j) ⊗ₜ[K] y) := by
  simp only [insert,LinearMap.sum_apply,TensorProduct.map_tmul]
  rfl

variable (q : P →ₗ[K] B)

def left (L : Type) [AddCommGroup L] [Module K L] :
    (L ⊗[K] P) →ₗ[K] L ⊗[K] B :=
  TensorProduct.map LinearMap.id q

def right (R : Type) [AddCommGroup R] [Module K R] :
    (B' ⊗[K] R) →ₗ[K] P' ⊗[K] R :=
  TensorProduct.map ((uP.toLinearMap.comp q.dualMap).comp uB.symm.toLinearMap) LinearMap.id

abbrev k (L : Type) [AddCommGroup L] [Module K L] := LinearMap.ker (left q L)
abbrev s (R : Type) [AddCommGroup R] [Module K R] := LinearMap.range (right uP uB q R)

/-- The elementary expansion of the transpose in the dual basis. -/
theorem expand (b : Basis ι K P) (f : Dual K P) :
    (∑ i, f (b i) • b.dualBasis i) = f := by
  apply LinearMap.ext
  intro x
  have h := congrArg f (b.sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,Basis.dualBasis_apply,
    smul_eq_mul,mul_comm] using h

/-- Sliding an arbitrary map to the other side of the coevaluation,
including all exterior tensor factors. -/
theorem transpose {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Basis ι K P) (c : Basis κ K B) (x : L) (y : R) :
    (∑ i, (x ⊗ₜ[K] q (b i)) ⊗ₜ[K] (uP (b.dualBasis i) ⊗ₜ[K] y)) =
      ∑ j, (x ⊗ₜ[K] c j) ⊗ₜ[K] (uP (q.dualMap (c.dualBasis j)) ⊗ₜ[K] y) := by
  calc
    _ = ∑ i, ∑ j, c.repr (q (b i)) j •
        ((x ⊗ₜ[K] c j) ⊗ₜ[K] (uP (b.dualBasis i) ⊗ₜ[K] y)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← c.sum_repr (q (b i))]
      simp only [TensorProduct.tmul_sum,TensorProduct.sum_tmul,TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul']
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← expand b (q.dualMap (c.dualBasis j))]
      simp only [TensorProduct.tmul_sum,TensorProduct.sum_tmul,TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul',LinearMap.dualMap_apply,Basis.dualBasis_apply,map_sum,map_smul]

theorem insert_eq {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Basis ι K P) (c : Basis κ K P) :
    insert uP b L R = insert uP c L R := by
  apply TensorProduct.ext'
  intro x y
  rw [insert_pure,insert_pure]
  exact transpose uP LinearMap.id b c x y

/-- The unnormalized coevaluation is natural even for non-square q. -/
theorem slide {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Basis ι K P) (c : Basis κ K B) (x : L ⊗[K] R) :
    TensorProduct.map (left q L) LinearMap.id (insert uP b L R x) =
      TensorProduct.map LinearMap.id (right uP uB q R) (insert uB c L R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [insert_pure,map_sum,TensorProduct.map_tmul,left,right,LinearMap.id_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact transpose uP q b c x y
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]

/-- The first quotient map is equivalent to applying the left q. -/
def recover (L : Type) [AddCommGroup L] [Module K L] :
    ((L ⊗[K] P) ⧸ k q L) →ₗ[K] L ⊗[K] B :=
  (k q L).liftQ (left q L) le_rfl

theorem recover_out (x : (L ⊗[K] P) ⊗[K] R) :
    TensorProduct.map (recover q L) LinearMap.id (outL (k q L) R x) =
      TensorProduct.map (left q L) LinearMap.id x := by
  rw [outL,TensorProduct.map_map,LinearMap.id_comp]
  have h : (recover q L).comp (k q L).mkQ = left q L :=
    (k q L).liftQ_mkQ _ _
  rw [h]

/-- Residual vanishing in a tensor product of two quotients. -/
def Killed {E H : Type} [AddCommGroup E] [Module K E]
    [AddCommGroup H] [Module K H] (A : Submodule K E) (S : Submodule K H)
    (x : E ⊗[K] H) : Prop := outR S (E ⧸ A) (outL A H x) = 0
theorem kill_pair {E F G H : Type}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup G] [Module K G] [AddCommGroup H] [Module K H]
    (a : E →ₗ[K] F) (b : G →ₗ[K] H) (g : F →ₗ[K] E)
    (hg : ∀ x, a (g x) = x) (u : E ⊗[K] H) (v : F ⊗[K] G)
    (he : TensorProduct.map a LinearMap.id u = TensorProduct.map LinearMap.id b v) :
    Killed (LinearMap.ker a) (LinearMap.range b) u := by
  unfold Killed
  let r := (LinearMap.ker a).mkQ.comp g
  let t := (LinearMap.range b).mkQ
  have hr : r.comp a = (LinearMap.ker a).mkQ := by
    apply LinearMap.ext
    intro x
    apply sub_eq_zero.mp
    change (LinearMap.ker a).mkQ (g (a x)) - (LinearMap.ker a).mkQ x = 0
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [LinearMap.mem_ker,map_sub,hg,sub_self]
  have ht : t.comp b = 0 := by
    apply LinearMap.ext
    intro y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
  have h := congrArg (TensorProduct.map r t) he
  simp only [TensorProduct.map_map,LinearMap.comp_id,ht,hr] at h
  rw [outR,outL,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
  change TensorProduct.map (LinearMap.ker a).mkQ t u = 0
  rw [h]
  simp

theorem vanish {κ : Type} [Fintype κ] [DecidableEq κ]
    (g : B →ₗ[K] P) (hg : ∀ y, q (g y) = y)
    (b : Basis ι K P) (c : Basis κ K B) (x : L ⊗[K] R) :
    Killed (E := L ⊗[K] P) (H := P' ⊗[K] R) (k q L) (s uP uB q R) (insert uP b L R x) := by
  have h : ∀ z, left q L (left g L z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [left,TensorProduct.map_tmul,LinearMap.id_apply,hg]
    | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  exact kill_pair (E := L ⊗[K] P) (F := L ⊗[K] B) (G := B' ⊗[K] R)
    (H := P' ⊗[K] R) (left q L) (right uP uB q R) (left g L) h (insert uP b L R x) (insert uB c L R x)
    (slide uP uB q b c x)

def takeLeft (f : Dual K B) (L : Type) [AddCommGroup L] [Module K L] :
    (L ⊗[K] B) →ₗ[K] L :=
  (TensorProduct.rid K L).toLinearMap.comp (TensorProduct.map LinearMap.id f)

def takeRight (u : P) (R : Type) [AddCommGroup R] [Module K R] :
    (P' ⊗[K] R) →ₗ[K] R :=
  (TensorProduct.lid K R).toLinearMap.comp (TensorProduct.map
    ((Dual.eval K P u).comp uP.symm.toLinearMap) LinearMap.id)

theorem detect (b : Basis ι K P) (f : Dual K B) (u : P)
    (h : f (q u) = 1) (x : L ⊗[K] R) :
    TensorProduct.map (takeLeft f L) (takeRight uP u R)
      (TensorProduct.map (left q L) LinearMap.id (insert uP b L R x)) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    have hz := congrArg (f.comp q) (b.sum_repr u)
    simp only [map_sum,map_smul,LinearMap.comp_apply,smul_eq_mul,h] at hz
    simp only [insert_pure,map_sum,TensorProduct.map_tmul,left,LinearMap.id_apply,
      takeLeft,takeRight,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul,TensorProduct.rid_tmul,Dual.eval_apply,LinearEquiv.symm_apply_apply,
      Basis.dualBasis_apply,TensorProduct.tmul_smul,← TensorProduct.smul_tmul',
      smul_smul,← Finset.sum_smul]
    rw [hz,one_smul]
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]

theorem injective_of (b : Basis ι K P) (f : Dual K B) (u : P) (h : f (q u) = 1) :
    Function.Injective ((outL (K := K) (V := L ⊗[K] P) (k q L) (P' ⊗[K] R)).comp (insert uP b L R)) := by
  intro x y e
  have h₀ := congrArg (TensorProduct.map (recover q L) (LinearMap.id (M := P' ⊗[K] R))) e
  have h₁ := (recover_out (L := L) (R := P' ⊗[K] R) q (insert uP b L R x)).symm.trans
    (h₀.trans (recover_out (L := L) (R := P' ⊗[K] R) q (insert uP b L R y)))
  exact (detect uP q b f u h x).symm.trans
    ((congrArg (TensorProduct.map (takeLeft f L) (takeRight uP u R)) h₁).trans (detect uP q b f u h y))

variable [FiniteDimensional K B] [Nontrivial B]

theorem injective (g : B →ₗ[K] P) (hg : ∀ y, q (g y) = y) (b : Basis ι K P) :
    Function.Injective ((outL (k q L) (P' ⊗[K] R)).comp (insert uP b L R)) := by
  let a := finBasis K B
  let j : Fin (finrank K B) := ⟨0,Module.finrank_pos⟩
  apply injective_of uP q b (a.dualBasis j) (g (a j))
  rw [hg,Basis.dualBasis_apply_self,ite_eq_left rfl]

/-- The two purely linear-algebraic hypotheses of TensorCut.cell_zero. -/
theorem conditions (g : B →ₗ[K] P) (hg : ∀ y, q (g y) = y) (b : Basis ι K P) :
    (∀ x, Killed (k q L) (s uP uB q R) (insert uP b L R x)) ∧
      Function.Injective ((outL (k q L) (P' ⊗[K] R)).comp (insert uP b L R)) :=
  ⟨vanish uP uB q g hg b (finBasis K B),injective uP q g hg b⟩

omit [FiniteDimensional K B] in
/-- A scalar r with qT=rq is unique. This supplies the coefficient
contracted by the geometric pullback even over a residue characteristic
dividing dim B. -/
theorem unique (g : B →ₗ[K] P) (hg : ∀ y, q (g y) = y)
    (x y : K) (h : x • q = y • q) : x = y := by
  obtain ⟨z,hz⟩ := exists_ne (0 : B)
  have he := LinearMap.congr_fun h (g z)
  rw [LinearMap.smul_apply,LinearMap.smul_apply,hg] at he
  exact (smul_left_injective K hz) he

section Matrices
open Matrix
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def dualModel (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] :
    Dual K (ι → K) ≃ₗ[K] (ι → K) := (Pi.basisFun K ι).dualBasis.equivFun

theorem dual_apply (f : Dual K (ι → K)) (i : ι) :
    dualModel K ι f i = f (Pi.single i 1) := by
  rw [dualModel,Basis.equivFun_apply,Basis.dualBasis_repr,Pi.basisFun_apply]

theorem dual_row (q : Matrix κ ι K) (f : Dual K (κ → K)) :
    dualModel K ι (q.mulVecLin.dualMap f) = qᵀ *ᵥ dualModel K κ f := by
  ext i
  rw [dual_apply,LinearMap.dualMap_apply,mulVecLin_apply,mulVec_single_one]
  have he := congrArg f ((Pi.basisFun K κ).sum_repr (q.col i))
  simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,Matrix.col_apply,
    Pi.basisFun_apply] at he
  rw [← he]
  simp only [mulVec,dotProduct,transpose_apply,dual_apply]

theorem matrix_pure (x : L) (y : R) :
    insert (dualModel K ι) (Pi.basisFun K ι) L R (x ⊗ₜ[K] y) =
      ∑ i : ι, (x ⊗ₜ[K] Pi.single i (1:K)) ⊗ₜ[K] (Pi.single i (1:K) ⊗ₜ[K] y) := by
  rw [insert_pure]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : dualModel K ι ((Pi.basisFun K ι).dualBasis i) = Pi.single i 1 := by
    ext j
    rw [dualModel,Basis.equivFun_apply,Basis.repr_self_apply,Pi.single_apply]
    simp only [eq_comm]
  rw [ht,Pi.basisFun_apply]

theorem matrix_conditions [Nonempty κ] {q : Matrix κ ι K} {g : Matrix ι κ K}
    (hg : q * g = 1) :
    (∀ x, Killed (k q.mulVecLin L)
      (s (dualModel K ι) (dualModel K κ) q.mulVecLin R)
      (insert (dualModel K ι) (Pi.basisFun K ι) L R x)) ∧
    Function.Injective ((outL (k q.mulVecLin L) ((ι → K) ⊗[K] R)).comp
      (insert (dualModel K ι) (Pi.basisFun K ι) L R)) := by
  apply conditions _ _ _ g.mulVecLin _ (Pi.basisFun K ι)
  intro x
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,hg,one_mulVec]

end Matrices

end LeanK6.Flag.Coev
