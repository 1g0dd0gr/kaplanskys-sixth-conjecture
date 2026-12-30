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

public import LeanK6.SphereIntegrality.Arithmetic.Closed
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Local unramifiedness on a smooth proper test curve follows from the
trace formula for the two j_* extensions with their boundary terms.
Purity separates the higher cohomology. The calculation requires no
prescribed Euler factor at the puncture.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Curve
open Polynomial
open scoped Classical

theorem moment {F : (ℂ → ℂ) →ₗ[ℂ] ℂ}
    (s : Finset ℂ) (support : ∀ f, (∀ z ∈ s, f z = 0) → F f = 0)
    (h : ∀ n : ℕ, 0 < n → F (fun z => z^n) = 0)
    (f : ℂ → ℂ) (f0 : f 0 = 0) : F f = 0 := by
  have P (p : ℂ[X]) : F (fun z => p.eval z * z) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : (fun z => (p+q).eval z * z) =
          (fun z => p.eval z * z) + (fun z => q.eval z * z) := by
        funext z; rw [eval_add,add_mul,Pi.add_apply]
      rw [e,map_add,hp,hq,add_zero]
    | monomial n a =>
      have e : (fun z => (monomial n a).eval z * z) =
          a • (fun z : ℂ => z^(n+1)) := by
        funext z
        rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,
          Pi.smul_apply,smul_eq_mul,pow_succ,mul_assoc]
      rw [e,map_smul,h _ (Nat.succ_pos n),smul_zero]
  let g (z : ℂ) := f z / z
  let p := Lagrange.interpolate s id g
  have e (z) (hz : z ∈ s) : p.eval z * z = f z := by
    have eval : p.eval z = g z :=
      Lagrange.eval_interpolate_at_node g (Set.injOn_id (s := (s : Set ℂ))) hz
    rw [eval]
    by_cases zero : z = 0
    · rw [zero,f0,mul_zero]
    exact div_mul_cancel₀ (f z) zero
  have t := support (f - (fun z => p.eval z * z)) (by
    intro z hz; rw [Pi.sub_apply,e z hz,sub_self])
  rwa [map_sub,P,sub_zero] at t

structure Spectrum (d : ℕ) (B : Type*) where
  fixed : ℕ
  bound : fixed ≤ d
  zero : Fin fixed → ℂ
  high : ℕ
  positive : Fin high → ℂ
  sign : Fin high → ℂ
  pure : ∀ i, ‖positive i‖ ≠ 1
  rank : B → ℕ
  le : ∀ b, rank b ≤ d
  localFrob : ∀ b, Fin (rank b) → ℂ

namespace Spectrum
variable {d : ℕ} {B : Type*} [Fintype B] (A C : Spectrum d B)

def evaluate : (ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ i, f (A.zero i)) + (∑ i, A.sign i * f (A.positive i)) -
    ∑ b, ∑ j, f (A.localFrob b j)
  map_add' f g := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_add,Finset.mul_sum]
    simp only [mul_left_comm a]

def support : Finset ℂ :=
  Finset.univ.image A.zero ∪ Finset.univ.image A.positive ∪
    Finset.univ.biUnion (fun b => Finset.univ.image (A.localFrob b))

theorem on_support (f : ℂ → ℂ) (h : ∀ z ∈ A.support, f z = 0) : A.evaluate f = 0 := by
  have hz (i) : f (A.zero i) = 0 := h _ (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))))
  have hp (i) : f (A.positive i) = 0 := h _ (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))))
  have hb (b i) : f (A.localFrob b i) = 0 := h _ (Finset.mem_union.mpr (Or.inr
    (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)))
  simp [evaluate,hz,hp,hb]

def Same : Prop :=
  ∀ n : ℕ, 0 < n → A.evaluate (fun z => z^n) = C.evaluate (fun z => z^n)

theorem Same.eval (h : A.Same C) (f : ℂ → ℂ) (f0 : f 0 = 0) :
    A.evaluate f = C.evaluate f := by
  apply sub_eq_zero.mp
  refine moment (F := A.evaluate-C.evaluate) (A.support ∪ C.support) ?_ ?_ f f0
  · intro g hg
    rw [LinearMap.sub_apply,A.on_support g (fun z hz => hg z (Finset.mem_union.mpr (.inl hz))),
      C.on_support g (fun z hz => hg z (Finset.mem_union.mpr (.inr hz))),sub_zero]
  intro n hn
  rw [LinearMap.sub_apply,h n hn,sub_self]

end Spectrum
end Curve
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! On a cover where all the source boundary stalks are full and pure of
weight zero, the sum of all target rank drops is bounded by the rank.
Thus d+1 distinct lifts above a single point detect unramifiedness.
No equality of local factors or ranks is needed. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Curve
open scoped Classical

def light (z : ℂ) : ℂ := if ‖z‖ = 1 then 1 else 0

def weight {n : ℕ} (f : Fin n → ℂ) : ℕ :=
  ∑ i, if ‖f i‖ = 1 then 1 else 0

theorem weight_le {n : ℕ} (f : Fin n → ℂ) : weight f ≤ n := by
  have h : weight f ≤ ∑ _ : Fin n, 1 := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> simp
  simpa using h

theorem weight_full {n : ℕ} (f : Fin n → ℂ) (h : ∀ i, ‖f i‖ = 1) : weight f = n := by
  simp [weight,h]

namespace Spectrum
variable {d : ℕ} {B : Type*} [Fintype B] (A C : Spectrum d B)

theorem light_eq : A.evaluate light =
    (weight A.zero : ℂ) - ((∑ b, weight (A.localFrob b) : ℕ) : ℂ) := by
  simp [evaluate,light,A.pure,weight,Nat.cast_sum]

theorem equality (h : A.Same C) :
    weight A.zero + ∑ b, weight (C.localFrob b) =
    weight C.zero + ∑ b, weight (A.localFrob b) := by
  have e := Same.eval A C h light (by simp [light])
  rw [light_eq,light_eq,sub_eq_sub_iff_add_eq_add] at e
  exact_mod_cast e

def Full : Prop := ∀ b, A.rank b = d ∧ ∀ i, ‖A.localFrob b i‖ = 1

theorem no_drop (h : A.Same C) (a : A.Full) :
    ∑ b, (d - C.rank b) ≤ d := by
  have zero := (weight_le A.zero).trans A.bound
  have fw (b) : weight (A.localFrob b) = d :=
    (weight_full _ (a b).2).trans (a b).1
  have top : ∑ b, weight (C.localFrob b) ≤ ∑ b, C.rank b :=
    Finset.sum_le_sum (fun b _ => weight_le _)
  have hsum : (∑ b, (d-C.rank b)) + (∑ b, C.rank b) = ∑ _ : B, d := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (C.le b)
  have eq := equality A C h
  simp only [fw,← hsum] at eq
  omega

theorem detects (h : A.Same C) (a : A.Full)
    {w : ℕ} (points : Finset B) (s : d < points.card)
    (constant : ∀ b ∈ points, C.rank b = w) : w = d := by
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.zero_le d |>.trans_lt s)
  have le : w ≤ d := by rw [← constant b hb]; exact C.le b
  by_contra ne
  have l : d < ∑ b ∈ points, (d-C.rank b) := by
    have c : ∑ _ ∈ points, 1 ≤ ∑ b ∈ points, (d-C.rank b) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [constant j hj]
      omega
    exact s.trans_le (by simpa using c)
  have bound : ∑ b ∈ points, (d-C.rank b) ≤ ∑ b, (d-C.rank b) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact (l.trans_le (bound.trans (no_drop A C h a))).false

end Spectrum
end Curve
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
