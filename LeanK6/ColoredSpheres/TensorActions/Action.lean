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

public import LeanK6.ColoredSpheres.TensorActions.Tower
public import LeanK6.ColoredSpheres.RibbonOperators.WordPivot
public import LeanK6.ColoredSpheres.RibbonOperators.PairPad

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! §§3.3, 4.1. The tensor powers act on the words of labels, and the
full twists about consecutive strands act through elements of the tensor
powers. -/
noncomputable section
open TensorProduct Coalgebra HopfAlgebra
namespace LeanK6.PeriodMaps.Tensor
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
universe u w
variable {k : Type u} [Field k] {D : Type u} [Ring D] [HopfAlgebra k D] [Module.Finite k D]

/-- The action of a tensor product of algebras on a tensor product of modules. -/
def both {A B X Y : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] (a : A →ₐ[k] Module.End k X)
    (b : B →ₐ[k] Module.End k Y) : A ⊗[k] B →ₐ[k] Module.End k (X ⊗[k] Y) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := X) (N := Y)).comp
    (Algebra.TensorProduct.map a b)

variable {I : Type w} (C : I → Label k D)

/-- The action of a tensor power on a word. -/
def act₀ : ∀ p : List I, Pow k D p.length →ₐ[k] Module.End k (wordOf C p).X
  | [] => Algebra.ofId k (Module.End k k)
  | i::p => both (C i).act (act₀ p)

theorem act₀_cons (i : I) (p : List I) (d : D) (b : Pow k D p.length) (x : (C i).X)
    (y : (wordOf C p).X) : act₀ C (i::p) (cons d b) (x ⊗ₜ[k] y) =
      ((C i).act d x) ⊗ₜ[k] (act₀ C p b y) := rfl

/-- The action on a word of given length. -/
def act (p : List I) {m : ℕ} (h : p.length = m) : Pow k D m →ₐ[k] Module.End k (wordOf C p).X :=
  h ▸ act₀ C p

theorem act_rfl (p : List I) : act C p rfl = act₀ C p := rfl

theorem act_cons (i : I) (p : List I) {m : ℕ} (h : p.length = m) (h' : (i::p).length = m+1) (d : D)
    (b : Pow k D m) (x : (C i).X) (y : (wordOf C p).X) :
    act C (i::p) h' (cons d b) (x ⊗ₜ[k] y) = ((C i).act d x) ⊗ₜ[k] (act C p h b y) := by
  subst h; rfl

/-- The diagonal elements on the first strands act through the action on the first word. -/
theorem join_diag (p q : List I) (d : D) (v : (wordOf C p).X) (w : (wordOf C q).X) :
    joinOf C p q ((wordOf C p).act d v ⊗ₜ[k] w) =
      act₀ C (p++q) (diagAt p.length (p++q).length d) (joinOf C p q (v ⊗ₜ[k] w)) := by
  induction p generalizing d with
  | nil =>
    change k at v
    change (counit (R:=k) d*v) • w = act₀ C q (diagAt 0 q.length d) (v • w)
    rw [diagAt_zero,map_smul (act₀ C q),map_one (act₀ C q),LinearMap.smul_apply,
      one_apply_eq_self,smul_smul]
  | cons i p ih =>
    change (C i).X ⊗[k] (wordOf C p).X at v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.add_tmul,hx,hy]
    | tmul x y =>
      change joinOf C (i::p) q (pair (C i).act (wordOf C p).act d (x ⊗ₜ[k] y) ⊗ₜ[k] w) =
        act₀ C (i::(p++q)) (spread (diagAt p.length (p++q).length) d)
          (x ⊗ₜ[k] joinOf C p q (y ⊗ₜ[k] w))
      rw [pair_apply _ _ (ℛ k d),spread_apply _ d (ℛ k d),TensorProduct.sum_tmul,map_sum,map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [join_cons,ih,act₀_cons]

/-- An element on the first strands. -/
def curls (c : D) : ∀ t m : ℕ, Pow k D m
  | 0, _ => 1
  | _+1, 0 => 1
  | t+1, m+1 => cons c (curls c t m)

variable (T : Crossing k D)

/-- The element of the full twist about the first t strands. -/
def block (t m : ℕ) : Pow k D m := diagAt t m T.twist*curls T.curl t m

/-- The element of the full twist about the t strands after the first a. -/
def turn : ∀ a t m : ℕ, Pow k D m
  | 0, t, m => block T t m
  | _+1, _, 0 => 1
  | a+1, t, m+1 => cons 1 (turn a t m)

section Twist
variable (hs : Function.Involutive (antipode k (A := D)))
include hs

theorem diagAt_twist (m : ℕ) : (diagAt 0 m T.twist : Pow k D m) = 1 := by
  rw [diagAt_zero,twist_counit T hs,one_smul]

theorem block_zero (m : ℕ) : block T 0 m = 1 := by
  rw [block,diagAt_twist T hs]
  exact one_mul 1

theorem block_succ (t m : ℕ) : block T (t+1) (m+1) =
    diagAt (t+1) (m+1) T.twist*cons T.curl (diagAt t m T.curl*block T t m) := by
  rw [block,block,← mul_assoc,← map_mul,T.curl_twist hs,map_one,one_mul]
  rfl

theorem join_whole (p q : List I) (v : (wordOf C p).X) (w : (wordOf C q).X) :
    joinOf C p q (whole C T p v ⊗ₜ[k] w) =
      act₀ C (p++q) (block T p.length (p++q).length) (joinOf C p q (v ⊗ₜ[k] w)) := by
  induction p with
  | nil =>
    change _ = act₀ C ([]++q) (block T 0 ([]++q).length) _
    rw [block_zero T hs,map_one]
    rfl
  | cons i p ih =>
    change (C i).X ⊗[k] (wordOf C p).X at v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.add_tmul,hx,hy]
    | tmul x y =>
      rw [whole_step C T hs,join_diag,join_cons,join_diag,ih]
      change act₀ C (i::(p++q)) _ _ = act₀ C (i::(p++q)) (block T (p.length+1) ((p++q).length+1)) _
      rw [block_succ T hs,map_mul,mul_apply_eq_comp]
      congr 1
      change _ = act₀ C (i::(p++q)) (cons T.curl _) (x ⊗ₜ[k] joinOf C p q (y ⊗ₜ[k] w))
      rw [act₀_cons,map_mul,mul_apply_eq_comp]

/-- The full twist about consecutive strands acts through its element. -/
theorem tracks_turn (p : List I) {m : ℕ} (h : p.length = m) {a t : ℕ} (ht : a+t ≤ m) :
    ∃ f : (wordOf C p).X ≃ₗ[k] (wordOf C p).X, Tracks C T (DiskBraids.twist m a t) f ∧
      ∀ x, f x = act C p h (turn T a t m) x := by
  induction a generalizing p m with
  | zero =>
    obtain ⟨q,s,rfl,hq⟩ : ∃ q s, p = q++s ∧ q.length = t :=
      ⟨p.take t,p.drop t,(List.take_append_drop t p).symm,by rw [List.length_take]; omega⟩
    subst h
    subst hq
    refine ⟨_,(tracks_whole C T q).postTwist s (by omega),fun x => ?_⟩
    obtain ⟨z,rfl⟩ := (joinOf C q s).surjective x
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul v w =>
      rw [mapJoin_tmul]
      exact join_whole C T hs q s v w
  | succ a ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    match p with
    | [] => exact absurd h (Nat.succ_ne_zero m).symm
    | i::p =>
      have h' : p.length = m := Nat.succ.inj h
      obtain ⟨f,hf,e⟩ := ih p h' (by omega)
      refine ⟨inside C i f,?_,fun x => ?_⟩
      · have := hf.push i h'
        rwa [DiskBraids.up_twist] at this
      · change (C i).X ⊗[k] (wordOf C p).X at x
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add,map_add,hx,hy]
        | tmul x y =>
          change _ = act C (i::p) h (cons 1 (turn T a t m)) (x ⊗ₜ[k] y)
          rw [inside_apply,e,act_cons C i p h' h,map_one,one_apply_eq_self]
end Twist
end LeanK6.PeriodMaps.Tensor
end
