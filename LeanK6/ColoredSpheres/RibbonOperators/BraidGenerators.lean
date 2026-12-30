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

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Schreier

@[expose] public section

/-! # The abstract Artin group before taking the linear image -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids

variable {G : Type*} [Group G] (m : ℕ)

/-- The standard disk generators are indexed from zero by adjacent positions. Generators
outside the range of a word act as the identity. -/
inductive Rel : FreeGroup ℕ → Prop
  | small (i : ℕ) (h : m ≤ i+1) : Rel (.of i)
  | far (i j : ℕ) (h : i+1 < j) :
      Rel (.of i * .of j * (.of j * .of i)⁻¹)
  | three (i : ℕ) (h : i+2 < m) :
      Rel (.of i * .of (i+1) * .of i * (.of (i+1) * .of i * .of (i+1))⁻¹)

abbrev Disk := PresentedGroup {r | Rel m r}

def gen (i : ℕ) : Disk m := PresentedGroup.of i

structure Relations (b : ℕ → G) : Prop where
  small : ∀ i, m ≤ i+1 → b i = 1
  far : ∀ i j, i+1 < j → b i * b j = b j * b i
  three : ∀ i, i+2 < m → b i * b (i+1) * b i = b (i+1) * b i * b (i+1)

theorem relations : Relations m (gen m) where
  small i h := PresentedGroup.one_of_mem (rels := {r | Rel m r}) (Rel.small i h)
  far i j h := by
    have e := PresentedGroup.one_of_mem (rels := {r | Rel m r}) (Rel.far i j h)
    exact mul_inv_eq_one.mp e
  three i h := by
    have e := PresentedGroup.one_of_mem (rels := {r | Rel m r}) (Rel.three i h)
    exact mul_inv_eq_one.mp e

variable {m} {b : ℕ → G}

theorem Relations.rel (h : Relations m b) : ∀ r, Rel m r → FreeGroup.lift b r = 1 := by
  intro r hr
  cases hr with
  | small i hi => simp [h.small i hi]
  | far i j he => simp [h.far i j he,-mul_inv_rev]
  | three i hi => simp [h.three i hi,-mul_inv_rev]

def Relations.lift (h : Relations m b) : Disk m →* G :=
  PresentedGroup.toGroup (rels := {r | Rel m r}) h.rel

@[simp] theorem Relations.lift_gen (h : Relations m b) (i : ℕ) : h.lift (gen m i) = b i :=
  PresentedGroup.toGroup.of h.rel

theorem Relations.tail (h : Relations (m+1) b) : Relations m (fun i => b (i+1)) where
  small i hi := h.small (i+1) (by omega)
  far i j he := h.far (i+1) (j+1) (by omega)
  three i hi := h.three (i+1) (by omega)

end LeanK6.ColoredSpheres.Braid.DiskBraids
