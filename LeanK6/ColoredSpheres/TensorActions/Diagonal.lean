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

public import LeanK6.ColoredSpheres.TensorActions.Trace
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false

/-! §4.1. The elements of a tensor power which commute with the diagonal
elements. The diagonal elements on m+1 factors come from the ones on m
factors and the last factor. By the invariance of the trace and the
involutive antipode the partial trace preserves the invariant elements. -/
noncomputable section
open TensorProduct Coalgebra HopfAlgebra
namespace LeanK6.PeriodMaps.Tensor
universe u
variable {k : Type u} [Field k] {D : Type u} [Ring D] [HopfAlgebra k D] [Module.Finite k D]

/-- The diagonal elements. -/
abbrev diag (m : ℕ) : D →ₐ[k] Pow k D m := diagAt m m

/-- A diagonal element on the first factors and an element of the last one. -/
def beside (m : ℕ) : D ⊗[k] D →ₐ[k] Pow k D (m+1) :=
  Algebra.TensorProduct.lift ((left m).comp (diag m)) (tail m) fun a d => left_tail (diag m a) d

theorem beside_tmul (m : ℕ) (a d : D) : (beside m (a ⊗ₜ[k] d) : Pow k D (m+1)) =
    left m (diag m a)*tail m d := Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem diagAt_one (m : ℕ) (d : D) : (diagAt 1 (m+1) d : Pow k D (m+1)) = first m d := by
  let F : D ⊗[k] k →ₗ[k] Pow k D (m+1) :=
    TensorProduct.map LinearMap.id (Algebra.linearMap k (Pow k D m))
  have h (x : D ⊗[k] D) : Algebra.TensorProduct.map (AlgHom.id k D) (diagAt 0 m) x =
      F ((counit (R:=k)).lTensor D x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  refine (h (comul d)).trans ?_
  rw [Coalgebra.lTensor_counit_comul]
  change cons d (algebraMap k (Pow k D m) 1) = _
  rw [map_one,first_apply]

/-- The diagonal elements from the first factors and the last one. -/
theorem beside_comul (m : ℕ) (d : D) : (beside m (comul d) : Pow k D (m+1)) = diag (m+1) d := by
  induction m generalizing d with
  | zero =>
    have h (x : D ⊗[k] D) : beside 0 x =
        (first 0 : D →ₐ[k] Pow k D 1) (TensorProduct.lid k D ((counit (R:=k)).rTensor D x)) := by
      induction x using TensorProduct.inductionOn with
      | tmul x y =>
        rw [beside_tmul,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,map_smul]
        change algebraMap k (Pow k D 1) (counit (R:=k) x)*first 0 y = _
        rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    rw [h,Coalgebra.rTensor_counit_comul,TensorProduct.lid_tmul,one_smul]
    exact (diagAt_one 0 d).symm
  | succ m ih =>
    have h (x : D ⊗[k] D) : beside (m+1) x =
        Algebra.TensorProduct.map (AlgHom.id k D) (beside m)
          (TensorProduct.assoc k D D D ((comul (R:=k)).rTensor D x)) := by
      induction x using TensorProduct.inductionOn with
      | tmul a d =>
        rw [beside_tmul,LinearMap.rTensor_tmul,← (ℛ k a).eq,TensorProduct.sum_tmul,map_sum,map_sum]
        change (under (left m)).comp (spread (diag m)) a*_ = _
        rw [under_spread,spread_apply _ a (ℛ k a),Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tail_succ,cons_mul,mul_one]
        change _ = cons ((ℛ k a).left i) (beside m ((ℛ k a).right i ⊗ₜ[k] d))
        rw [beside_tmul]
        rfl
      | add x y hx hy => simp only [map_add,hx,hy]
    have g (x : D ⊗[k] D) : Algebra.TensorProduct.map (AlgHom.id k D) (beside m)
        ((comul (R:=k)).lTensor D x) =
          Algebra.TensorProduct.map (AlgHom.id k D) (diag (m+1) : D →ₐ[k] Pow k D (m+1)) x := by
      induction x using TensorProduct.inductionOn with
      | tmul a d =>
        rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,ih]
      | add x y hx hy => simp only [map_add,hx,hy]
    rw [h,Coalgebra.coassoc_apply,g]
    rfl

/-- Elements which commute with the diagonal ones. -/
def Invariant {m : ℕ} (x : Pow k D m) : Prop := ∀ d : D, Commute (diag m d) x

theorem Invariant.left {m : ℕ} {x : Pow k D m} (hx : Invariant x) :
    Invariant (left m x) := by
  intro d
  rw [← beside_comul]
  generalize comul (R:=k) d = y
  induction y using TensorProduct.inductionOn with
  | tmul a d =>
    rw [beside_tmul]
    exact ((hx a).map (Tensor.left m)).mul_left (left_tail x d).symm
  | add x y hx hy => rw [map_add]; exact hx.add_left hy

section Antipode
variable (m : ℕ) (μ : D ⊗[k] D →ₗ[k] D) (hμ : ∀ d, μ (comul d) = counit (R:=k) d • 1)
include hμ

/-- The diagonal elements of the first factors by cancelling the last one. -/
theorem beside_cancel (d : D) : beside m (μ.lTensor D
    (TensorProduct.assoc k D D D ((comul (R:=k)).rTensor D (comul d)))) =
      (left m (diag m d) : Pow k D (m+1)) := by
  rw [Coalgebra.coassoc_apply,← LinearMap.comp_apply,← LinearMap.lTensor_comp]
  have e : μ.comp (comul (R:=k)) = (Algebra.linearMap k D).comp (counit (R:=k)) := by
    apply LinearMap.ext
    intro d
    exact (hμ d).trans (Algebra.algebraMap_eq_smul_one _).symm
  rw [e,LinearMap.lTensor_comp,LinearMap.comp_apply,Coalgebra.lTensor_counit_comul,
    LinearMap.lTensor_tmul,beside_tmul,Algebra.linearMap_apply,map_one,map_one,mul_one]
end Antipode

variable {l : D →ₗ[k] k} (hl : InvariantIntegral l) (hs : Function.Involutive (antipode k (A := D)))
include hl hs

/-- The partial trace preserves the invariant elements. -/
theorem Invariant.last {m : ℕ} {x : Pow k D (m+1)} (hx : Invariant x) :
    Invariant (last l m x) := by
  let S := antipode k (A := D)
  let μ : D ⊗[k] D →ₗ[k] D := (LinearMap.mul' k D).comp (S.lTensor D)
  let ν : D ⊗[k] D →ₗ[k] D := (S.comp (LinearMap.mul' k D)).comp (S.rTensor D)
  have hμ (d : D) : μ (comul d) = counit (R:=k) d • 1 :=
    (HopfAlgebra.mul_antipode_lTensor_comul_apply d).trans (Algebra.algebraMap_eq_smul_one _)
  have hν (d : D) : ν (comul d) = counit (R:=k) d • 1 := by
    change S (LinearMap.mul' k D (S.rTensor D (comul d))) = _
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply,Algebra.algebraMap_eq_smul_one,map_smul,
      HopfAlgebra.antipode_one]
  have hν' (a h : D) : ν (a ⊗ₜ[k] h) = S h*a := by
    change S (S a*h) = _
    rw [RegularTrace.antipode_product k]
    exact congrArg (S h*·) (hs a)
  have right (y : D ⊗[k] D) (a h : D) (hy : y = a ⊗ₜ[k] h) : beside m (μ.lTensor D
      (TensorProduct.assoc k D D D ((comul (R:=k)).rTensor D y))) = diag (m+1) a*tail m (S h) := by
    subst hy
    rw [← beside_comul m a,LinearMap.rTensor_tmul]
    generalize comul (R:=k) a = z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      rw [TensorProduct.assoc_tmul,LinearMap.lTensor_tmul,beside_tmul,beside_tmul]
      change _*tail m (c*S h) = _
      rw [map_mul,mul_assoc]
    | add x y hx hy => rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,add_mul,hx,hy]
  have left' (y : D ⊗[k] D) (a h : D) (hy : y = a ⊗ₜ[k] h) : beside m (ν.lTensor D
      (TensorProduct.assoc k D D D ((comul (R:=k)).rTensor D y))) = tail m (S h)*diag (m+1) a := by
    subst hy
    rw [← beside_comul m a,LinearMap.rTensor_tmul]
    generalize comul (R:=k) a = z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      rw [TensorProduct.assoc_tmul,LinearMap.lTensor_tmul,beside_tmul,beside_tmul,hν',map_mul,
        ← mul_assoc,(left_tail _ _).eq,mul_assoc]
    | add x y hx hy => rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,mul_add,hx,hy]
  have move (y : D ⊗[k] D) : Tensor.last l m (beside m (ν.lTensor D
      (TensorProduct.assoc k D D D ((comul (R:=k)).rTensor D y)))*x) = Tensor.last l m (x*beside m
        (μ.lTensor D (TensorProduct.assoc k D D D ((comul (R:=k)).rTensor D y)))) := by
    induction y using TensorProduct.inductionOn with
    | tmul a h =>
      rw [left' _ a h rfl,right _ a h rfl,mul_assoc,last_tail hl,(hx a).eq,mul_assoc]
    | add y z hy hz => simp only [map_add,add_mul,mul_add,hy,hz]
  intro d
  have := move (comul d)
  rw [beside_cancel m ν hν,beside_cancel m μ hμ,last_mul,last_mul_right] at this
  exact this
omit hl hs

theorem split_one {m : ℕ} (b : Pow k D m) : split m (cons 1 b) = cons 1 (cons 1 b) := by
  change (Algebra.TensorProduct.assoc k k k D D (Pow k D m))
    (Bialgebra.comulAlgHom k D 1 ⊗ₜ[k] b) = _
  rw [map_one]
  rfl

/-- Two strands: an invariant element beside the others commutes with the elements which come from
doubling the first strand. -/
theorem Invariant.left_double {x : Pow k D 2} (hx : Invariant x) (y : Pow k D 2) :
    Commute (Tensor.left 2 x) (double 2 0 y) := by
  have h₁ (d : D) : Commute (Tensor.left 2 x) (double 2 0 (first 1 d : Pow k D 2)) := by
    have e : double 2 0 (first 1 d : Pow k D 2) = Tensor.left 2 (diag 2 d) := by
      rw [← diagAt_one]
      exact (DFunLike.congr_fun (double_diagAt (m := 2) 0 1 (by omega)) d).trans
        (DFunLike.congr_fun (left_diagAt (m := 2) 2 le_rfl) d).symm
    rw [e]
    exact ((hx d).map (Tensor.left 2)).symm
  have h₂ (d : D) : Commute (Tensor.left 2 x) (double 2 0 (tail 1 d : Pow k D 2)) := by
    have e : double 2 0 (tail 1 d : Pow k D 2) = tail 2 d := split_one (tail 0 d)
    rw [e]
    exact left_tail x d
  induction y using cons_induction with
  | add y z hy hz => rw [map_add]; exact hy.add_right hz
  | tmul a b =>
    induction b using cons_induction with
    | add y z hy hz =>
      have e : (cons a (y+z) : Pow k D 2) = cons a y+cons a z := TensorProduct.tmul_add a y z
      rw [e,map_add]
      exact hy.add_right hz
    | tmul d c =>
      change k at c
      have e : (cons a (cons d (c : Pow k D 0)) : Pow k D 2) = c • (first 1 a*tail 1 d) := by
        change _ = c • (cons a 1*cons 1 (cons d 1))
        rw [cons_mul,mul_one,one_mul]
        change a ⊗ₜ[k] (d ⊗ₜ[k] c) = c • (a ⊗ₜ[k] (d ⊗ₜ[k] (1:k)))
        rw [← TensorProduct.tmul_smul,← TensorProduct.tmul_smul,smul_eq_mul,mul_one]
      rw [e,map_smul,map_mul]
      exact ((h₁ a).mul_right (h₂ d)).smul_right c

section Central
variable {z : D} (hz : ∀ d : D, Commute z d)
include hz

/-- The turn of one strand is central. -/
theorem bit_single {m a : ℕ} (ha : a < m) (x : Pow k D m) : Commute (bit z a (a+1) m) x := by
  induction m generalizing a with
  | zero => exact absurd ha (Nat.not_lt_zero a)
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => exact hx.add_right hy
    | tmul d b =>
      cases a with
      | zero =>
        change Commute (diagAt 1 (m+1) z) _
        rw [diagAt_one,first_apply]
        change cons z 1*cons d b = cons d b*cons z 1
        rw [cons_mul,cons_mul,one_mul,mul_one,(hz d).eq]
      | succ a =>
        change cons 1 (bit z a (a+1) m)*cons d b = cons d b*cons 1 (bit z a (a+1) m)
        rw [cons_mul,cons_mul,one_mul,mul_one,(ih (Nat.lt_of_succ_lt_succ ha) b).eq]

theorem diag_diagAt {m b : ℕ} (hb : b+1 ≤ m) (d : D) :
    Commute (diag m d : Pow k D m) (diagAt (b+1) m z) := by
  induction b generalizing m with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hb)
    exact (bit_single hz (Nat.succ_pos m) _).symm
  | succ b ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hb)
    have pos : 0 < m := by omega
    have e₁ := DFunLike.congr_fun (double_diagAt (k := k) (D := D) (m := m) 0 m pos) d
    have e₂ := DFunLike.congr_fun (double_diagAt (k := k) (D := D) (m := m) 0 (b+1) pos) z
    rw [cut_first] at e₂
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [cut_first] at e₁
    have := (ih (m := n+1) (by omega)).map (double (n+1) 0)
    change Commute ((double (n+1) 0).comp (diagAt (n+1) (n+1)) d)
      ((double (n+1) 0).comp (diagAt (b+1) (n+1)) z) at this
    rwa [e₁,e₂] at this

/-- The turns of the disks are invariant. -/
theorem bit_invariant {m a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    Invariant (bit z a b m : Pow k D m) := by
  intro d
  induction m generalizing a b d with
  | zero => exact absurd (Nat.lt_of_lt_of_le hab hb) (Nat.not_lt_zero a)
  | succ m ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hab)
    cases a with
    | zero => exact diag_diagAt hz hb d
    | succ a =>
      change Commute (spread (diag m) d) (cons 1 (bit z a b m))
      rw [spread_apply _ d (ℛ k d)]
      refine Commute.sum_left _ _ _ fun i _ => ?_
      change cons _ _*cons _ _ = cons _ _*cons _ _
      rw [cons_mul,cons_mul,mul_one,one_mul,
        (ih (Nat.lt_of_succ_lt_succ hab) (Nat.le_of_succ_le_succ hb) _).eq]
end Central
end LeanK6.PeriodMaps.Tensor
end
