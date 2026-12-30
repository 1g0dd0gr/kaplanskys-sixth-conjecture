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

public import LeanK6.ColoredSpheres.Meridians.RegularMeridian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Matrix models of the tensor, dual, unit and biproduct actions -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

def outerMap : J ⊗[K] J →ₗ[K] Matrix (X × Y) (X × Y) K :=
  (TensorProduct.lift (Matrix.kroneckerBilinear (R:=K))).comp
    (TensorProduct.map P.toLinearMap Q.toLinearMap)

theorem outerMap_apply (a b : J) : outerMap P Q (a ⊗ₜ[K] b) = P a ⊗ₖ Q b := rfl

def external : J ⊗[K] J →ₐ[K] Matrix (X × Y) (X × Y) K := by
  refine AlgHom.ofLinearMap (outerMap P Q) ?_ ?_
  · rw [Algebra.TensorProduct.one_def,outerMap_apply,map_one,map_one]
    exact Matrix.one_kronecker_one
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [add_mul,map_add,hx,hz]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [mul_add,map_add,hy,hz]
    | tmul c d => rw [Algebra.TensorProduct.tmul_mul_tmul,outerMap_apply,
        outerMap_apply,outerMap_apply,map_mul,map_mul,Matrix.mul_kronecker_mul]

theorem external_apply (a b : J) : external P Q (a ⊗ₜ[K] b) = P a ⊗ₖ Q b := rfl

def pair : J →ₐ[K] Matrix (X × Y) (X × Y) K :=
  (external P Q).comp (Bialgebra.comulAlgHom K J)
theorem pair_eq (a : J) : pair P Q a = external P Q (comul a) := rfl
theorem pair_apply {a : J} (r : Coalgebra.Repr K a (J × J)) :
    pair P Q a = ∑ i ∈ r.index, P (r.left i) ⊗ₖ Q (r.right i) := by
  rw [pair_eq,← r.eq,map_sum]; rfl

def unit (K J : Type*) [Field K] [Ring J] [HopfAlgebra K J] :
    J →ₐ[K] Matrix Unit Unit K :=
  (Algebra.ofId K _).comp (Bialgebra.counitAlgHom K J)

theorem unit_apply (a : J) : unit K J a = ε a • 1 := by
  change algebraMap K (Matrix Unit Unit K) (ε a) = _
  rw [Algebra.algebraMap_eq_smul_one]

def dual : J →ₐ[K] Matrix X X K :=
  AlgHom.ofLinearMap
    ((Matrix.transposeLinearEquiv X X K K).toLinearMap.comp (P.toLinearMap.comp S))
    (by change (P (S 1))ᵀ = 1; simp)
    (by intro x y; change (P (S (x*y)))ᵀ = (P (S x))ᵀ * (P (S y))ᵀ
        rw [antipode_product K,map_mul,Matrix.transpose_mul])

theorem dual_apply (a : J) : dual P a = (P (S a))ᵀ := rfl

def direct {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i, J →ₐ[K] Matrix (V i) (V i) K) :
    J →ₐ[K] Matrix (Σ i, V i) (Σ i, V i) K :=
  AlgHom.ofLinearMap
    { toFun := fun g => Matrix.blockDiagonal' (fun i => A i g)
      map_add' := by intro a b; simp only [map_add]; exact Matrix.blockDiagonal'_add _ _
      map_smul' := by intro c a; simp only [map_smul,RingHom.id_apply]
                      exact Matrix.blockDiagonal'_smul c (fun i => A i a) }
    (by simp only [LinearMap.coe_mk,AddHom.coe_mk,map_one]; exact Matrix.blockDiagonal'_one)
    (by intro a b; simp only [LinearMap.coe_mk,AddHom.coe_mk,map_mul]
        exact Matrix.blockDiagonal'_mul _ _)

theorem direct_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i, J →ₐ[K] Matrix (V i) (V i) K) (g : J) :
    direct A g = Matrix.blockDiagonal' (fun i => A i g) := rfl

def Hom (f : Matrix Y X K) : Prop := ∀ h : J, Q h * f = f * P h

def Maps : Submodule K (Matrix Y X K) where
  carrier := {f | Hom P Q f}
  zero_mem' g := by simp
  add_mem' {x y} hx hy g := by rw [Matrix.mul_add,Matrix.add_mul,hx g,hy g]
  smul_mem' c x hx g := by rw [Matrix.mul_smul,Matrix.smul_mul,hx g]

theorem identity : Hom P P 1 := fun g => by rw [Matrix.one_mul,Matrix.mul_one]

theorem comp {f : Matrix Y X K} {g : Matrix Z Y K} (hf : Hom P Q f) (hg : Hom Q R g) :
    Hom P R (g * f) := by
  intro h; rw [← Matrix.mul_assoc,hg h,Matrix.mul_assoc,hf h,Matrix.mul_assoc]

theorem tensor_map {f : Matrix Y X K} {g : Matrix W Z K} (hf : Hom P Q f) (hg : Hom R U g) :
    Hom (pair P R) (pair Q U) (f ⊗ₖ g) := by
  intro h
  rw [pair_apply Q U (ℛ K h),pair_apply P R (ℛ K h),Matrix.sum_mul,Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul,hf _,hg _]

theorem transpose {f : Matrix Y X K} (hf : Hom P Q f) :
    Hom (dual Q) (dual P) fᵀ := by
  intro g
  rw [dual_apply,dual_apply,← Matrix.transpose_mul,← Matrix.transpose_mul,hf _]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Matrix coherence maps and ordered dual conventions -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

def shift (K : Type*) [Field K] {X Y : Type} [DecidableEq Y] (e : X ≃ Y) : Matrix Y X K :=
  Matrix.of fun y x => if y = e x then 1 else 0

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] in
theorem mul_shift (A : Matrix Z Y K) (e : X ≃ Y) (i : Z) (j : X) :
    (A * shift K e) i j = A i (e j) := by
  simp [shift,Matrix.mul_apply]

omit [Fintype Y] [Fintype Z] [DecidableEq Z] in
theorem shift_mul (A : Matrix X Z K) (e : X ≃ Y) (i : Y) (j : Z) :
    (shift K e * A) i j = A (e.symm i) j := by
  simp [shift,Matrix.mul_apply,← Equiv.symm_apply_eq e]

theorem shift_shift (e : X ≃ Y) : shift K e.symm * shift K e = 1 := by
  ext x y
  rw [mul_shift]
  simp [shift,Matrix.one_apply]

theorem shift_eq (e : X ≃ Y) (A : Matrix Y Y K) (B : Matrix X X K)
    (h : ∀ x y, B x y = A (e x) (e y)) :
    A * shift K e = shift K e * B := by
  ext x y
  rw [mul_shift,shift_mul,h,Equiv.apply_symm_apply]

theorem invert (e : X ≃ Y) (h : Hom P Q (shift K e)) :
    Hom Q P (shift K e.symm) := by
  intro g
  have hv := congrArg (fun M => shift K e.symm * M * shift K e.symm) (h g)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (shift K e.symm * Q g),
    show shift K e * shift K e.symm = 1 from shift_shift e.symm,Matrix.mul_one,
    ← Matrix.mul_assoc,shift_shift,Matrix.one_mul] at hv
  exact hv.symm

def coeff (x y : X) : Dual K J where
  toFun g := P g x y
  map_add' a b := by rw [map_add];rfl
  map_smul' c a := by rw [map_smul];rfl

theorem coeff_apply (x y : X) (g : J) : coeff P x y g = P g x y := rfl

theorem coeff_pair (x u : X) (y v : Y) :
    coeff (pair P Q) (x,y) (u,v) = conv (coeff P x u) (coeff Q y v) := by
  ext g
  rw [coeff_apply,conv_apply,pair_apply P Q (ℛ K g)]
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,coeff_apply]

theorem coeff_dual (x y : X) : coeff (dual P) x y = (coeff P y x).comp S := rfl

theorem coeff_unit (x y : Unit) : coeff (unit K J) x y = ε := by
  ext g
  rw [coeff_apply,unit_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem reindex (e : X ≃ Y) (h : ∀ x y, coeff P x y = coeff Q (e x) (e y)) :
    Hom P Q (shift K e) :=
  fun g => shift_eq e _ _ (fun x y => LinearMap.congr_fun (h x y) g)

theorem assoc : Hom (pair (pair P Q) R) (pair P (pair Q R))
    (shift K (Equiv.prodAssoc X Y Z)) := by
  apply reindex
  rintro ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
  simp only [Equiv.prodAssoc_apply,coeff_pair,conv_assoc]

theorem left : Hom (pair (unit K J) P) P (shift K (Equiv.punitProd X)) := by
  apply reindex
  rintro ⟨a,x⟩ ⟨b,y⟩
  rw [coeff_pair,show coeff (unit K J) a b = convUnit from coeff_unit a b,convUnit_left]
  rfl

theorem right : Hom (pair P (unit K J)) P (shift K (Equiv.prodPUnit X)) := by
  apply reindex
  rintro ⟨x,a⟩ ⟨y,b⟩
  rw [coeff_pair,show coeff (unit K J) a b = convUnit from coeff_unit a b,convUnit_right]
  rfl

theorem double (hs : Function.Involutive S) : dual (dual P) = P := by
  ext g x y; rw [dual_apply,dual_apply,hs,Matrix.transpose_transpose]

theorem reverse : Hom (dual (pair P Q)) (pair (dual Q) (dual P))
    (shift K (Equiv.prodComm X Y)) := by
  apply reindex
  rintro ⟨x,y⟩ ⟨u,v⟩
  simp only [coeff_dual,coeff_pair,Equiv.prodComm_apply,Prod.swap_prod_mk]
  ext g
  rw [LinearMap.comp_apply,conv,LinearMap.comp_apply,LinearMap.comp_apply,antipode_comul,conv_apply]
  simp only [map_sum,TensorProduct.map_tmul,LinearMap.mul'_apply,LinearMap.comp_apply,mul_comm]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Intertwining matrices as ordinary invariant columns -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

def column : Matrix Y X K ≃ₗ[K] Matrix (X × Y) Unit K where
  toFun f := Matrix.of fun z _ => f z.2 z.1
  invFun z := Matrix.of fun y x => z (x,y) ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem column_apply (f : Matrix Y X K) (z : X × Y) (u : Unit) :
    column f z u = f z.2 z.1 := rfl

abbrev cable := pair (dual P) Q

omit [DecidableEq X] [DecidableEq Y] in
theorem column_kron (A : Matrix X X K) (B : Matrix Y Y K) (f : Matrix Y X K) :
    (Aᵀ ⊗ₖ B) * column f = column (B * f * A) := by
  ext ⟨x,y⟩ u
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.transpose_apply,column_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_assoc,mul_comm]

theorem cable_apply (hs : Function.Involutive S) (f : Matrix Y X K) (g : J) :
    cable P Q (S g) * column f = column
      (∑ i ∈ (ℛ K g).index, Q (S ((ℛ K g).left i)) * f * P ((ℛ K g).right i)) := by
  rw [cable,pair_eq,antipode_comul,map_sum,Matrix.sum_mul,map_sum]
  simp only [external_apply,dual_apply,hs _,column_kron]

def mulPair (K : Type*) [Field K] (X Y Z : Type) [Fintype Y] :
    Matrix Z Y K →ₗ[K] Matrix Y X K →ₗ[K] Matrix Z X K where
  toFun A :=
    { toFun := (A * ·)
      map_add' := Matrix.mul_add A
      map_smul' := Matrix.mul_smul A }
  map_add' := by intro a b; ext; exact congrFun (congrFun (Matrix.add_mul ..) _) _
  map_smul' := by intro a b; ext; exact congrFun (congrFun (Matrix.smul_mul ..) _) _

theorem bend_iff (hs : Function.Involutive S) (f : Matrix Y X K) :
    Hom (unit K J) (cable P Q) (column f) ↔ Hom P Q f := by
  have h (g : J) : cable P Q (S g) * column f = column f * unit K J (S g) ↔
      (∑ i ∈ (ℛ K g).index, Q (S ((ℛ K g).left i)) * f * P ((ℛ K g).right i)) = ε g • f := by
    rw [cable_apply P Q hs,unit_apply,counit_antipode,Matrix.mul_smul,Matrix.mul_one,
      ← column.map_smul,column.injective.eq_iff]
  constructor
  · intro hh g
    have hc (a : J) := (h a).mp (hh (S a))
    let r := ℛ K g
    let B := (mulPair K X X Y).comp ((mulPair K X Y Y).flip f)
    let F := (TensorProduct.lift B).comp (TensorProduct.map Q.toLinearMap P.toLinearMap)
    have he := congrArg F (cancel_lr r)
    have hp (x y : J) : F (x ⊗ₜ[K] y) = Q x * f * P y := rfl
    simp only [map_sum,hp,map_mul,map_one,Matrix.one_mul,Matrix.mul_assoc] at he
    simp only [Matrix.mul_assoc] at hc
    simp only [← Matrix.mul_sum,hc,Matrix.mul_smul,← Matrix.smul_mul,← map_smul] at he
    have hx : ∑ i ∈ r.index, ε (r.right i) • r.left i = g := by
      simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using
        congrArg (TensorProduct.rid K J) (sum_tmul_counit_eq r)
    rwa [← Matrix.sum_mul,← map_sum,hx] at he
  · intro hh a
    obtain ⟨g,rfl⟩ := hs.surjective a
    apply (h g).mpr
    simp only [Matrix.mul_assoc,← hh _]
    simp only [← Matrix.mul_assoc,← map_mul,← Matrix.sum_mul,← map_sum,
      sum_antipode_mul_eq_smul,map_smul,map_one,Matrix.smul_mul,Matrix.one_mul]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Cups, caps and biproduct maps -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

def down (K : Type*) [Field K] (X : Type) [DecidableEq X] : Matrix Unit (X × X) K :=
  Matrix.of fun _ z => (1 : Matrix X X K) z.1 z.2
def up (K : Type*) [Field K] (X : Type) [DecidableEq X] : Matrix (X × X) Unit K :=
  (down K X)ᵀ

theorem up_eq (K : Type*) [Field K] (X : Type) [DecidableEq X] :
    up K X = column (1 : Matrix X X K) := by
  ext ⟨x,y⟩ u
  simp [up,down,column_apply,Matrix.one_apply,eq_comm]

theorem cup (hs : Function.Involutive S) :
    Hom (unit K J) (pair (dual P) P) (up K X) := by
  rw [up_eq]; exact (bend_iff P P hs _).mpr (identity P)

theorem cupLeft (hs : Function.Involutive S) :
    Hom (unit K J) (pair P (dual P)) (up K X) := by
  simpa only [double P hs] using cup (dual P) hs

theorem capLeft : Hom (pair (dual P) P) (unit K J) (down K X) := by
  intro h
  have he (A B : Matrix X X K) (u : Unit) (z : X × X) :
      (down K X * (Aᵀ ⊗ₖ B)) u z = (A*B) z.1 z.2 := by
    simp [down,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [unit_apply,Matrix.smul_mul,Matrix.one_mul,pair_apply _ _ (ℛ K h),Matrix.mul_sum]
  ext u z
  simp only [Matrix.sum_apply,dual_apply,he]
  simp only [← Matrix.sum_apply,← map_mul,← map_sum,
    sum_antipode_mul_eq_smul,map_smul,map_one,Matrix.smul_apply,down,Matrix.of_apply]

theorem cap (hs : Function.Involutive S) :
    Hom (pair P (dual P)) (unit K J) (down K X) := by
  simpa only [double P hs] using capLeft (dual P)

theorem dunit : dual (unit K J) = unit K J := by
  ext g i j
  rw [dual_apply,unit_apply,unit_apply,counit_antipode,Matrix.transpose_smul,Matrix.transpose_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i, J →ₐ[K] Matrix (V i) (V i) K)

def inj (K : Type*) [Field K] (V : ι → Type) [∀ i, DecidableEq (V i)] (i : ι) :
    Matrix (Σ j, V j) (V i) K :=
  Matrix.of fun a j => if a = ⟨i,j⟩ then 1 else 0

theorem inc (i : ι) : Hom (A i) (direct A) (inj K V i) := by
  intro g
  ext ⟨j,x⟩ y
  by_cases h : j = i
  · subst j
    simp [direct_apply,inj,Matrix.mul_apply]
  · simp [direct_apply,inj,Matrix.mul_apply,h]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ h

theorem proj (i : ι) : Hom (direct A) (A i) (inj K V i)ᵀ := by
  intro g
  ext y ⟨j,x⟩
  by_cases h : j = i
  · subst j
    simp [direct_apply,inj,Matrix.mul_apply]
  · simp [direct_apply,inj,Matrix.mul_apply,h]
    exact (Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)).symm

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end
