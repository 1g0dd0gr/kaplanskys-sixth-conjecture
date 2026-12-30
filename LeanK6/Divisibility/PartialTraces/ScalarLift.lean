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

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Scalar lifting and contraction

The scalar lifting property of §6.2 gives the contraction estimate.
A gauge takes the value +∞ on a zero map, so the inequalities are
formulated without subtracting infinite quantities.
-/

namespace LeanK6.PartialTrace
open Matrix

abbrev Value := WithTop ℝ
variable {K X P B : Type*} [Field K]

/-- Auxiliary presentations may depend on ε, and objects of equal dimension may carry
different norms. Admissibility restricts the norm laws to morphisms. -/
structure Aux (K X P : Type*) where
  Label : Type
  size : Label → ℕ
  goodRow : ∀ j, (Fin (size j) → K) → Prop
  goodPair : ∀ j, (Fin (size j) → Matrix P P K) → Prop
  row : ∀ j, (Fin (size j) → K) → Value
  pair : ∀ j, (Fin (size j) → Matrix P P K) → Value
  joint : ∀ j, (X → Fin (size j) → K) → Value

variable [Fintype P] [Fintype B] [DecidableEq B]

def close {Y : Type*} (M : X → Matrix P P K) (t : Y → Matrix P P K) :
    X → Y → K := fun x y => trace (M x * t y)

def ptr (L : X → Matrix B B K) : X → K := fun x => trace (L x)

/-- The contraction uses composition and tensor additivity from §6.1 at the specified
inputs. -/
structure Compatible (G : Aux K X P) (M : X → Matrix P P K)
    (L : X → Matrix B B K) (sM sR : Value) : Prop where
  finite : ∀ j a, G.goodRow j a → a ≠ 0 → G.row j a ≠ ⊤
  closeLower : ∀ j t, G.goodPair j t →
    sM + G.pair j t ≤ G.joint j (close M t)
  tensorExact : ∀ j a, G.goodRow j a →
    G.joint j (fun x y => ptr L x * a y) = sR + G.row j a

/-- The scalar-lifting hypothesis of §6.2 in coordinates.
No norm on B or on maps with codomain B is used here. -/
def HasScalarLifts (G : Aux K X P) (q : Matrix B P K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (j : G.Label) (t₀ : Fin (G.size j) → Matrix P B K)
    (a : Fin (G.size j) → K),
      G.goodRow j a ∧ G.goodPair j (fun y => t₀ y * q) ∧ a ≠ 0 ∧
      (∀ y, q * t₀ y = a y • (1 : Matrix B B K)) ∧
      G.row j a < G.pair j (fun y => t₀ y * q) + (ε : Value)

/-- The closure equality requires no crossing: it is rectangular
cyclicity of ordinary trace. -/
theorem close_eq {Y : Type*} (M : X → Matrix P P K)
    (L : X → Matrix B B K) (q : Matrix B P K)
    (t₀ : Y → Matrix P B K) (a : Y → K)
    (hM : ∀ x, q * M x = L x * q)
    (ht : ∀ y, q * t₀ y = a y • (1 : Matrix B B K)) :
    close M (fun y => t₀ y * q) = fun x y => ptr L x * a y := by
  funext x y
  change trace (M x * (t₀ y * q)) = trace (L x) * a y
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hM,
      Matrix.mul_assoc, ht, Matrix.mul_smul, Matrix.mul_one, trace_smul,
      smul_eq_mul, mul_comm]

theorem value_le_of_eps {a b : Value} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : Value)) :
    a ≤ b := by
  induction b using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top =>
      have hc := h 1 zero_lt_one
      rw [← WithTop.coe_add] at hc
      exact False.elim ((WithTop.coe_lt_top _).not_ge hc)
    | coe a =>
      apply WithTop.coe_le_coe.mpr
      apply le_of_forall_pos_le_add
      intro ε hε
      have hc := h ε hε
      rwa [← WithTop.coe_add, WithTop.coe_le_coe] at hc

theorem closure_bound (G : Aux K X P) (M : X → Matrix P P K)
    (L : X → Matrix B B K) (q : Matrix B P K)
    (hM : ∀ x, q * M x = L x * q)
    {sM sR : Value} (hc : Compatible G M L sM sR) (hl : HasScalarLifts G q) :
    sM ≤ sR := by
  apply value_le_of_eps
  intro ε hε
  obtain ⟨j,t₀,a,ha,ht,ha0,hq,he⟩ := hl ε hε
  have h1 := hc.closeLower j _ ht
  rw [close_eq M L q t₀ a hM hq, hc.tensorExact j a ha] at h1
  apply (WithTop.add_le_add_iff_right (hc.finite j a ha ha0)).mp
  calc
    _ ≤ sM + (G.pair j (fun y => t₀ y * q) + (ε : Value)) := add_le_add le_rfl he.le
    _ = sM + G.pair j (fun y => t₀ y * q) + (ε : Value) := (add_assoc ..).symm
    _ ≤ sR + G.row j a + (ε : Value) := add_le_add h1 le_rfl
    _ = _ := add_right_comm _ _ _

end LeanK6.PartialTrace
