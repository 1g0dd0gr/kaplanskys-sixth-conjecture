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

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Bialgebra.Basic

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false

/-! §4.1. The tensor powers of a Hopf algebra. The coproduct doubles a
factor, and the unit adds a factor. The iterated coproduct puts an
element diagonally on the first factors. -/
noncomputable section
open TensorProduct Coalgebra
namespace LeanK6.PeriodMaps.Tensor
universe u

/-- A finite-dimensional algebra. -/
structure Alg (k : Type u) [Field k] where
  X : Type u
  [ring : Ring X]
  [algebra : Algebra k X]
  [finite : Module.Finite k X]

attribute [instance] Alg.ring Alg.algebra Alg.finite

variable (k : Type u) [Field k] (D : Type u) [Ring D] [HopfAlgebra k D] [Module.Finite k D]

/-- The tensor powers. -/
def tower : ℕ → Alg k
  | 0 => ⟨k⟩
  | m+1 => ⟨D ⊗[k] (tower m).X⟩

abbrev Pow (m : ℕ) : Type u := (tower k D m).X

variable {k D}

/-- A tensor with a first factor. -/
def cons {m : ℕ} (d : D) (b : Pow k D m) : Pow k D (m+1) := d ⊗ₜ[k] b

theorem cons_mul {m : ℕ} (d d' : D) (b b' : Pow k D m) :
    cons d b*cons d' b' = cons (d*d') (b*b') := Algebra.TensorProduct.tmul_mul_tmul d d' b b'

theorem cons_one (m : ℕ) : (cons 1 1 : Pow k D (m+1)) = 1 := rfl

@[elab_as_elim]
theorem cons_induction {m : ℕ} {p : Pow k D (m+1) → Prop} (x : Pow k D (m+1))
    (tmul : ∀ d b, p (cons d b)) (add : ∀ x y, p x → p y → p (x+y)) : p x := by
  change D ⊗[k] Pow k D m at x
  induction x using TensorProduct.inductionOn with
  | tmul d b => exact tmul d b
  | add x y hx hy => exact add x y hx hy

theorem linear_ext {m : ℕ} {V : Type*} [AddCommGroup V] [Module k V] {f g : Pow k D (m+1) →ₗ[k] V}
    (h : ∀ d b, f (cons d b) = g (cons d b)) : f = g := TensorProduct.ext' h

theorem hom_ext {m : ℕ} {B : Type*} [Ring B] [Algebra k B] {f g : Pow k D (m+1) →ₐ[k] B}
    (h : ∀ d b, f (cons d b) = g (cons d b)) : f = g :=
  AlgHom.toLinearMap_injective (linear_ext h)

/-- A map on the factors after the first. -/
def under {m n : ℕ} (f : Pow k D m →ₐ[k] Pow k D n) : Pow k D (m+1) →ₐ[k] Pow k D (n+1) :=
  Algebra.TensorProduct.map (AlgHom.id k D) f

theorem under_cons {m n : ℕ} (f : Pow k D m →ₐ[k] Pow k D n) (d : D) (b : Pow k D m) :
    under f (cons d b) = cons d (f b) := rfl

theorem under_comp {m n l : ℕ} (f : Pow k D m →ₐ[k] Pow k D n) (g : Pow k D n →ₐ[k] Pow k D l) :
    under (g.comp f) = (under g).comp (under f) := hom_ext fun _ _ => rfl

/-- The first factor. -/
def first (m : ℕ) : D →ₐ[k] Pow k D (m+1) := Algebra.TensorProduct.includeLeft

theorem first_apply (m : ℕ) (d : D) : (first m d : Pow k D (m+1)) = cons d 1 := rfl

/-- Adding a strand before the others. -/
def right (m : ℕ) : Pow k D m →ₐ[k] Pow k D (m+1) := Algebra.TensorProduct.includeRight

theorem right_apply {m : ℕ} (b : Pow k D m) : right m b = cons 1 b := rfl

/-- Adding a strand after the others. -/
def left : ∀ m, Pow k D m →ₐ[k] Pow k D (m+1)
  | 0 => Algebra.ofId k (Pow k D 1)
  | m+1 => under (left m)

theorem left_cons {m : ℕ} (d : D) (b : Pow k D m) : left (m+1) (cons d b) = cons d (left m b) := rfl

/-- The coproduct on the first factor. -/
def split (m : ℕ) : Pow k D (m+1) →ₐ[k] Pow k D (m+1+1) :=
  (Algebra.TensorProduct.assoc k k k D D (Pow k D m)).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k D) (AlgHom.id k (Pow k D m)))

theorem split_cons {m : ℕ} (d : D) (b : Pow k D m) (r : Repr k d (D × D)) :
    split m (cons d b) = ∑ i ∈ r.index, cons (r.left i) (cons (r.right i) b) := by
  change (Algebra.TensorProduct.assoc k k k D D (Pow k D m)) (comul (R:=k) d ⊗ₜ[k] b) = _
  rw [← r.eq,TensorProduct.sum_tmul,map_sum]
  rfl

/-- Doubling a strand. -/
def double : ∀ m : ℕ, ℕ → (Pow k D m →ₐ[k] Pow k D (m+1))
  | 0, _ => Algebra.ofId k (Pow k D 1)
  | m+1, 0 => split m
  | m+1, c+1 => under (double m c)

/-- An element put diagonally on the first b factors of m. -/
def diagAt : ∀ (b m : ℕ), D →ₐ[k] Pow k D m
  | 0, m => (Algebra.ofId k (Pow k D m)).comp (Bialgebra.counitAlgHom k D)
  | _+1, 0 => (Algebra.ofId k (Pow k D 0)).comp (Bialgebra.counitAlgHom k D)
  | b+1, m+1 => (Algebra.TensorProduct.map (AlgHom.id k D) (diagAt b m)).comp
      (Bialgebra.comulAlgHom k D)

theorem diagAt_zero (m : ℕ) (d : D) : (diagAt 0 m d : Pow k D m) = counit (R:=k) d • 1 :=
  Algebra.algebraMap_eq_smul_one _

/-- A family of elements over the coproduct. -/
def spread {m : ℕ} (g : D →ₐ[k] Pow k D m) : D →ₐ[k] Pow k D (m+1) :=
  (Algebra.TensorProduct.map (AlgHom.id k D) g).comp (Bialgebra.comulAlgHom k D)

theorem spread_apply {m : ℕ} (g : D →ₐ[k] Pow k D m) (d : D) (r : Repr k d (D × D)) :
    spread g d = ∑ i ∈ r.index, cons (r.left i) (g (r.right i)) := by
  change (Algebra.TensorProduct.map (AlgHom.id k D) g) (comul (R:=k) d) = _
  rw [← r.eq,map_sum]
  rfl

theorem diagAt_succ (b m : ℕ) : (diagAt (b+1) (m+1) : D →ₐ[k] Pow k D (m+1)) =
    spread (diagAt b m) := rfl

theorem under_spread {m n : ℕ} (f : Pow k D m →ₐ[k] Pow k D n) (g : D →ₐ[k] Pow k D m) :
    (under f).comp (spread g) = spread (f.comp g) := by
  apply AlgHom.ext
  intro d
  rw [AlgHom.comp_apply,spread_apply g d (ℛ k d),spread_apply _ d (ℛ k d),map_sum]
  rfl

/-- The coproduct is associative. -/
theorem split_spread {m : ℕ} (g : D →ₐ[k] Pow k D m) :
    (split m).comp (spread g) = spread (spread g) := by
  have left (x : D ⊗[k] D) : split m (Algebra.TensorProduct.map (AlgHom.id k D) g x) =
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id g.toLinearMap)
        (TensorProduct.assoc k D D D ((comul (R:=k)).rTensor D x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul,LinearMap.rTensor_tmul]
      refine (split_cons x (g y) (ℛ k x)).trans ?_
      rw [← (ℛ k x).eq,TensorProduct.sum_tmul,map_sum,map_sum]
      rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  have right (x : D ⊗[k] D) : Algebra.TensorProduct.map (AlgHom.id k D) (spread g) x =
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id g.toLinearMap)
        ((comul (R:=k)).lTensor D x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  apply AlgHom.ext
  intro d
  exact (left (comul d)).trans ((congrArg _ (Coalgebra.coassoc_apply d)).trans (right (comul d)).symm)

/-- The place of a cut after doubling the strand c. -/
def cut (c j : ℕ) : ℕ := if j ≤ c then j else j+1

theorem cut_zero (c : ℕ) : cut c 0 = 0 := ite_eq_left (Nat.zero_le c)
theorem cut_first (j : ℕ) : cut 0 (j+1) = j+1+1 := ite_eq_right (Nat.not_succ_le_zero j)
theorem cut_succ (c j : ℕ) : cut (c+1) (j+1) = cut c j+1 := by
  unfold cut
  by_cases h : j ≤ c
  · rw [ite_eq_left h,ite_eq_left (Nat.succ_le_succ h)]
  · rw [ite_eq_right h,ite_eq_right fun q => h (Nat.le_of_succ_le_succ q)]

theorem hom_counit {m n : ℕ} (f : Pow k D m →ₐ[k] Pow k D n) :
    f.comp (diagAt 0 m) = diagAt 0 n := by
  apply AlgHom.ext
  intro d
  rw [AlgHom.comp_apply,diagAt_zero,diagAt_zero,map_smul,map_one]

theorem double_diagAt {m : ℕ} (c b : ℕ) (hc : c < m) :
    (double m c).comp (diagAt b m : D →ₐ[k] Pow k D m) = diagAt (cut c b) (m+1) := by
  induction m generalizing c b with
  | zero => exact absurd hc (Nat.not_lt_zero c)
  | succ m ih =>
    cases b with
    | zero => rw [cut_zero]; exact hom_counit _
    | succ b =>
      cases c with
      | zero => rw [cut_first]; exact split_spread _
      | succ c =>
        rw [cut_succ]
        exact (under_spread _ _).trans (congrArg spread (ih c b (Nat.lt_of_succ_lt_succ hc)))

theorem left_diagAt {m : ℕ} (b : ℕ) (hb : b ≤ m) :
    (left m).comp (diagAt b m : D →ₐ[k] Pow k D m) = diagAt b (m+1) := by
  induction m generalizing b with
  | zero =>
    obtain rfl := Nat.le_zero.mp hb
    exact hom_counit _
  | succ m ih =>
    cases b with
    | zero => exact hom_counit _
    | succ b => exact (under_spread _ _).trans (congrArg spread (ih b (Nat.le_of_succ_le_succ hb)))

/-- An element put diagonally on the factors from a to b. -/
def bit (z : D) : ∀ a b m : ℕ, Pow k D m
  | 0, b, m => diagAt b m z
  | _+1, 0, _ => 1
  | _+1, _+1, 0 => 1
  | a+1, b+1, m+1 => cons 1 (bit z a b m)

theorem bit_right (z : D) (a b m : ℕ) : right m (bit z a b m : Pow k D m) =
    bit z (a+1) (b+1) (m+1) := rfl

theorem bit_double (z : D) {m c a b : ℕ} (hc : c < m) (hab : a < b) (hb : b ≤ m) :
    double m c (bit z a b m : Pow k D m) = bit z (cut c a) (cut c b) (m+1) := by
  induction m generalizing c a b with
  | zero => exact absurd hc (Nat.not_lt_zero c)
  | succ m ih =>
    cases a with
    | zero => rw [cut_zero]; exact DFunLike.congr_fun (double_diagAt c b hc) z
    | succ a =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hab)
      cases c with
      | zero =>
        rw [cut_first,cut_first]
        change split m (cons 1 (bit z a b m)) = cons 1 (cons 1 (bit z a b m))
        change (Algebra.TensorProduct.assoc k k k D D (Pow k D m))
          (Bialgebra.comulAlgHom k D 1 ⊗ₜ[k] bit z a b m) = _
        rw [map_one]
        rfl
      | succ c =>
        rw [cut_succ,cut_succ]
        exact congrArg (cons 1) (ih (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hab)
          (Nat.le_of_succ_le_succ hb))

theorem bit_left (z : D) {m a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    left m (bit z a b m : Pow k D m) = bit z a b (m+1) := by
  induction m generalizing a b with
  | zero => exact absurd (Nat.lt_of_lt_of_le hab hb) (Nat.not_lt_zero a)
  | succ m ih =>
    cases a with
    | zero => exact DFunLike.congr_fun (left_diagAt b hb) z
    | succ a =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hab)
      exact congrArg (cons 1) (ih (Nat.lt_of_succ_lt_succ hab) (Nat.le_of_succ_le_succ hb))

end LeanK6.PeriodMaps.Tensor
end
