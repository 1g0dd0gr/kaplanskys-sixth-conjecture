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

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! §3.2, tensoring columns over an algebra. A right-independent
family gives coordinate retractions for all ordered tensor words via
successive application of linear left inverses. -/
noncomputable section
open Module LinearMap Submodule
namespace LeanK6.ColoredSpheres.Orbit

variable {k I D B : Type*} [Field k] [Ring B] [Algebra k B]

/-- An ordered word in columns, evaluated at an ordered vector of rows. -/
def word (x : I → D → B) {n : ℕ} (w : Fin n → I) (a : Fin n → D) : B :=
  (List.ofFn (fun i => x (w i) (a i))).prod

theorem word_succ (x : I → D → B) {n : ℕ} (w : Fin (n+1) → I)
    (a : Fin (n+1) → D) :
    word x w a = x (w 0) (a 0) * word x (Fin.tail w) (Fin.tail a) := by
  unfold word
  rw [List.ofFn_succ, List.prod_cons]
  rfl

def columns (k : Type*) [Field k] [Algebra k B] [Fintype I] (x : I → D → B) :
    (I → B) →ₗ[k] (D → B) where
  toFun b a := ∑ i, x i a * b i
  map_add' b c := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r b := by ext; simp [Finset.smul_sum]

theorem left_recovery [Fintype I] [DecidableEq I] (x : I → D → B)
    (hi : Function.Injective (columns k x)) (j : I) :
    ∃ p : (D → B) →ₗ[k] B, ∀ i b, p (fun a => x i a * b) = if i = j then b else 0 := by
  obtain ⟨g,hg⟩ := (columns k x).exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  refine ⟨(proj j).comp g, ?_⟩
  intro i b
  let v : I → B := fun t => if i = t then b else 0
  have hv : columns k x v = fun a => x i a * b := by
    ext a
    simp [columns,v,mul_ite]
  rw [← hv, comp_apply, ← comp_apply g, hg]
  rfl

theorem tensor_recovery [Fintype I] [DecidableEq I] (x : I → D → B)
    (hi : Function.Injective (columns k x)) {n : ℕ} (w : Fin n → I) :
    ∃ p : ((Fin n → D) → B) →ₗ[k] B,
      ∀ v b, p (fun a => word x v a * b) = if v = w then b else 0 := by
  induction n with
  | zero =>
    refine ⟨proj (Fin.elim0 : Fin 0 → D), ?_⟩
    intro v b
    rw [ite_eq_left (Subsingleton.elim v w)]
    simp [word]
  | succ n ih =>
    obtain ⟨p, hp⟩ := left_recovery x hi (w 0)
    obtain ⟨q, hq⟩ := ih (Fin.tail w)
    let f : ((Fin (n+1) → D) → B) →ₗ[k] ((Fin n → D) → B) :=
      LinearMap.pi fun a => p.comp (LinearMap.pi fun b =>
        proj (Fin.cons (α := fun _ => D) b a))
    refine ⟨q.comp f, ?_⟩
    intro v b
    have hf (a : Fin n → D) :
        f (fun u => word x v u * b) a = if v 0 = w 0 then word x (Fin.tail v) a * b else 0 := by
      change p (fun t => word x v (Fin.cons (α := fun _ => D) t a) * b) = _
      simp only [word_succ, Fin.cons_zero, Fin.tail_cons, mul_assoc, hp]
    rw [comp_apply]
    by_cases h : v 0 = w 0
    · have e : v = w ↔ Fin.tail v = Fin.tail w :=
        ⟨fun h' => congrArg Fin.tail h', fun e => by
          calc v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail _).symm
               _ = w := by rw [h, e, Fin.cons_self_tail]⟩
      have eq : f (fun u => word x v u * b) = fun a => word x (Fin.tail v) a * b := by
        ext a
        rw [hf, ite_eq_left h]
      rw [eq, hq]
      simp only [e]
    · have h' : v ≠ w := fun hv => h (congrFun hv 0)
      have eq : f (fun u => word x v u * b) = 0 := by
        ext a
        rw [hf, ite_eq_right h]
        rfl
      rw [eq, map_zero, ite_eq_right h']

theorem tensor_mono [Fintype I] (x : I → D → B)
    (hi : Function.Injective (columns k x)) (n : ℕ) :
    Function.Injective (columns k (fun w : Fin n → I => word x w)) := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro c hc
  change c = 0
  ext w
  obtain ⟨p, hp⟩ := tensor_recovery x hi w
  have e : (∑ v, fun a => word x v a * c v) = 0 := by
    ext a
    rw [Finset.sum_apply]
    exact congrFun (LinearMap.mem_ker.mp hc) a
  have eq := congrArg p e
  simpa [map_sum, hp] using eq

theorem word_recovery [Fintype I] [DecidableEq I] (x : I → D → B)
    (hi : Function.Injective (columns k x)) {n : ℕ} (w : Fin n → I) :
    ∃ p : ((Fin n → D) → B) →ₗ[k] B, ∀ v, p (word x v) = if v = w then 1 else 0 := by
  obtain ⟨p, hp⟩ := left_recovery (fun v : Fin n → I => word x v) (tensor_mono x hi n) w
  exact ⟨p, fun v => by simpa only [mul_one] using hp v 1⟩

end LeanK6.ColoredSpheres.Orbit
end
