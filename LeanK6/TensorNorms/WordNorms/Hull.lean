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

public import LeanK6.TensorNorms.ValuedFields.UltraIntegral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A (Local p)-linear extension of the ultralimit of p-adic sequences

The domain consists of finite (Local p)-linear combinations of bounded sequences over
the ground field.
-/
noncomputable section
set_option maxHeartbeats 600000
namespace LeanK6.Ultra
open Module Filter
variable {p : ℕ} [Fact p.Prime]



inductive Tracks : (ℕ → (Local p)) → (Local p) → Prop
  | raw (c : (Local p)) (s : bounded (PadicAlgCl p)) :
      Tracks (fun k => c * base (PadicAlgCl p) (s.val k)) (c * reduce (PadicAlgCl p) s)
  | add {x y : ℕ → (Local p)} {a b : (Local p)} :
      Tracks x a → Tracks y b → Tracks (fun k => x k+y k) (a+b)

namespace Tracks
variable {x y : ℕ → (Local p)} {a b : (Local p)}

theorem ground (s : bounded (PadicAlgCl p)) : Tracks (p:=p) (fun k => base (PadicAlgCl p) (s.val k)) (reduce (PadicAlgCl p) s) := by
  simpa only [one_mul] using raw 1 s

theorem const (c : (Local p)) : Tracks (p:=p) (fun _ => c) c := by
  have e : Tracks (p:=p) (fun _ => c * base (PadicAlgCl p) 1) (c * reduce (PadicAlgCl p) 1) := raw c 1
  simpa only [map_one, mul_one] using e

theorem mul (h : Tracks (p:=p) x a) (f : Tracks (p:=p) y b) :
    Tracks (p:=p) (fun k => x k*y k) (a*b) := by
  induction h with
  | raw c s =>
    induction f with
    | raw d t =>
      have e : Tracks (p:=p) (fun k => c*d*base (PadicAlgCl p) (s.val k*t.val k)) (c*d*reduce (PadicAlgCl p) (s*t)) :=
        raw _ (s*t)
      simp only [map_mul, mul_mul_mul_comm c d] at e
      exact e
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh

theorem neg (h : Tracks (p:=p) x a) : Tracks (p:=p) (fun k => -x k) (-a) := by
  simpa only [neg_one_mul] using (const (p:=p) (-1)).mul h

theorem sub (h : Tracks (p:=p) x a) (f : Tracks (p:=p) y b) :
    Tracks (p:=p) (fun k => x k-y k) (a-b) := by
  simp only [sub_eq_add_neg]
  exact h.add f.neg

theorem sum {I : Type*} (s : Finset I) (f : ℕ → I → (Local p)) (b : I → (Local p))
    (h : ∀ i ∈ s, Tracks (p:=p) (fun k => f k i) (b i)) :
    Tracks (p:=p) (fun k => ∑ i ∈ s, f k i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0:(Local p))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

section
local instance : Algebra (PadicAlgCl p) (Local p) := (base (PadicAlgCl p)).toAlgebra
variable {I : Type*} (B : Basis I (PadicAlgCl p) (Local p))

theorem expand (h : Tracks (p:=p) x a) :
    ∃ f : I → bounded (PadicAlgCl p), (∀ i k, (f i).val k = B.repr (x k) i) ∧
      ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, B i * reduce (PadicAlgCl p) (f i) = a := by
  classical
  induction h with
  | raw c s =>
    refine ⟨fun i => constant (PadicAlgCl p) (B.repr c i) * s,?_,?_⟩
    · intro i k
      change B.repr c i * s.val k = B.repr (c * base (PadicAlgCl p) (s.val k)) i
      rw [mul_comm c, show base (PadicAlgCl p) (s.val k) * c = (s.val k) • c from
        (Algebra.smul_def _ _).symm, map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
    · filter_upwards [eventually_ge_atTop (B.repr c).support] with t ht
      have e : ∑ i ∈ t, B.repr c i • B i = c := by
        rw [← Finset.sum_subset ht]
        · exact B.linearCombination_repr c
        · intro i _ hi
          rw [Finsupp.notMem_support_iff.mp hi,zero_smul]
      calc
        _ = (∑ i ∈ t, B.repr c i • B i) * reduce (PadicAlgCl p) s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, ← mul_assoc,mul_comm (B i),Algebra.smul_def]
          rfl
        _ = _ := by rw [e]
  | add _ _ ih jh =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := jh
    refine ⟨fun i => f i+g i,?_,?_⟩
    · intro i k
      rw [map_add,Finsupp.add_apply,← hf,← hg]
      rfl
    · filter_upwards [ef,eg] with t ht hu
      simp only [map_add,mul_add,Finset.sum_add_distrib,ht,hu]

theorem unique (h : Tracks (p:=p) x a) (f : Tracks (p:=p) x b) : a = b := by
  let B := Module.Free.chooseBasis (PadicAlgCl p) (Local p)
  obtain ⟨r,hr,er⟩ := h.expand B
  obtain ⟨s,hs,es⟩ := f.expand B
  have e : r = s := funext fun i => Subtype.ext <| funext fun k => (hr i k).trans (hs i k).symm
  subst s
  obtain ⟨_,hu,hv⟩ := (er.and es).exists
  exact hu.symm.trans hv

end

end Tracks

def hull (p : ℕ) [Fact p.Prime] : Subalgebra (Local p) (ℕ → Local p) where
  carrier := {x | ∃ a, Tracks x a}
  algebraMap_mem' a := ⟨a,Tracks.const a⟩
  add_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,f⟩
    exact ⟨_,h.add f⟩
  mul_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,f⟩
    exact ⟨_,h.mul f⟩
  zero_mem' := ⟨0,Tracks.const (0 : Local p)⟩
  one_mem' := ⟨1,Tracks.const (1 : Local p)⟩

theorem tracked (x : hull p) : ∃ a, Tracks x.val a := x.property

def reading (p : ℕ) [Fact p.Prime] : hull p →ₐ[Local p] Local p where
  toFun x := (tracked x).choose
  map_zero' := (tracked (0 : hull p)).choose_spec.unique (Tracks.const 0)
  map_one' := (tracked (1 : hull p)).choose_spec.unique (Tracks.const 1)
  map_add' x y := (tracked (x+y)).choose_spec.unique
    ((tracked x).choose_spec.add (tracked y).choose_spec)
  map_mul' x y := (tracked (x*y)).choose_spec.unique
    ((tracked x).choose_spec.mul (tracked y).choose_spec)
  commutes' c := (tracked (algebraMap (Local p) (hull p) c)).choose_spec.unique (Tracks.const c)

theorem reading_spec (x : hull p) : Tracks x.val (reading p x) := (tracked x).choose_spec


end LeanK6.Ultra
