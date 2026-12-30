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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

def slope (x y : V → ℝ) (a b : V) : ℝ :=
  (x b - x a) / (y b - y a)

def xAt (x y : V → ℝ) (a b : V) (t : ℝ) : ℝ :=
  x a + slope x y a b * (t - y a)

def EdgeEq (a b c d : V) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Pairing (V : Type*) where
  a : V
  b : V
  c : V
  d : V
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

namespace Pairing

instance [Finite V] : Finite (Pairing V) :=
  Finite.of_injective (fun p : Pairing V => (p.a, p.b, p.c, p.d)) (by
    rintro ⟨a,b,c,d,h1,h2,h3,h4,h5,h6⟩ ⟨e,f,g,h,h7,h8,h9,h10,h11,h12⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl)

def Mates (p : Pairing V) (i j : V) : Prop :=
  EdgeEq i j p.a p.b ∨ EdgeEq i j p.c p.d

def Same (p q : Pairing V) : Prop :=
  (EdgeEq p.a p.b q.a q.b ∧ EdgeEq p.c p.d q.c q.d) ∨
  (EdgeEq p.a p.b q.c q.d ∧ EdgeEq p.c p.d q.a q.b)

def delta (p : Pairing V) (x y : V → ℝ) : ℝ :=
  slope x y p.a p.b - slope x y p.c p.d

def gap (p : Pairing V) (x y : V → ℝ) (t : ℝ) : ℝ :=
  xAt x y p.a p.b t - xAt x y p.c p.d t

def level (p : Pairing V) (x y : V → ℝ) : ℝ :=
  -p.gap x y 0 / p.delta x y

theorem gap_affine (p : Pairing V) (x y : V → ℝ) (t : ℝ) :
    p.gap x y t = p.gap x y 0 + p.delta x y * t := by
  unfold gap xAt delta
  ring

theorem meet_iff (p : Pairing V) (x y : V → ℝ) (t : ℝ)
    (h : slope x y p.a p.b ≠ slope x y p.c p.d) :
    xAt x y p.a p.b t = xAt x y p.c p.d t ↔ t = p.level x y := by
  have hd : p.delta x y ≠ 0 := sub_ne_zero.mpr h
  rw [← sub_eq_zero, ← gap, gap_affine, level, eq_div_iff hd]
  constructor <;> intro h' <;> linarith

theorem meet (p : Pairing V) (x y : V → ℝ)
    (h : slope x y p.a p.b ≠ slope x y p.c p.d) :
    xAt x y p.a p.b (p.level x y) = xAt x y p.c p.d (p.level x y) :=
  (p.meet_iff x y _ h).mpr rfl

end Pairing

structure Regular (x y : V → ℝ) : Prop where
  inj : Function.Injective y
  triple : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → xAt x y a b (y c) ≠ x c
  parallel : ∀ p : Pairing V, slope x y p.a p.b ≠ slope x y p.c p.d
  vertex : ∀ (p : Pairing V) i, p.level x y ≠ y i
  unique : ∀ p q : Pairing V, p.level x y = q.level x y → p.Same q

variable {x y : V → ℝ} {a b : V}

@[simp] theorem xAt_first (x y : V → ℝ) (a b : V) : xAt x y a b (y a) = x a := by
  simp [xAt]

theorem xAt_second (x y : V → ℝ) (a b : V) (h : y a ≠ y b) : xAt x y a b (y b) = x b := by
  rw [xAt, slope, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
  ring

theorem slope_symm (x y : V → ℝ) (a b : V) : slope x y b a = slope x y a b := by
  rw [slope, slope, ← neg_sub (x b), ← neg_sub (y b), neg_div_neg_eq]

theorem xAt_symm (x y : V → ℝ) (a b : V) (t : ℝ) (h : y a ≠ y b) :
    xAt x y b a t = xAt x y a b t := by
  have e := xAt_second x y a b h
  rw [xAt] at e
  rw [xAt, slope_symm, xAt]
  linarith

theorem Regular.meet_iff (reg : Regular x y) (p : Pairing V) (t : ℝ) :
    xAt x y p.a p.b t = xAt x y p.c p.d t ↔ t = p.level x y :=
  p.meet_iff x y t (reg.parallel p)

theorem Regular.meet (reg : Regular x y) (p : Pairing V) :
    xAt x y p.a p.b (p.level x y) = xAt x y p.c p.d (p.level x y) :=
  p.meet x y (reg.parallel p)

end LeanK6.Divisibility.LinkPosition
end

