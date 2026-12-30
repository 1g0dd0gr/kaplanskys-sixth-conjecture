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

public import LeanK6.TensorNorms.FiniteSubsets.Bilinear
public import LeanK6.InvariantTensors.Contractions.Limit

/-! # Bounded sequences and prescribed limits of scalar coordinates -/
@[expose] public section
noncomputable section
namespace LeanK6.Tower
open LeanK6.GroundField LeanK6.Ultra LeanK6.IntegralTensors
open LeanK6.IntegralTensors.Orbit Filter

variable {p : ℕ} [Fact p.Prime] {I : Type}
local notation "k" => PadicAlgCl p

def Bdd (x : ℕ → k) := x ∈ bounded k

def Lim (x : ℕ → k) (a : Local p) := ∃ hx : Bdd x, reduce k ⟨x,hx⟩ = a

variable {x y : ℕ → PadicAlgCl p} {a b : Local p}

theorem Bdd.const (c : k) : Bdd (fun _ => c) := (constant k c).property

theorem Bdd.integral (h : ∀ᶠ n in atTop, x n ∈ integers p) : Bdd x :=
  bounded_of_local p (t := 0) (h.filter_mono Nat.hyperfilter_le_atTop)

theorem Bdd.scaled {c : k} (hc : c ≠ 0) (h : ∀ᶠ n in atTop, c * x n ∈ integers p) :
    Bdd x := by
  have he : x = (fun _ : ℕ => c⁻¹) * fun n => c * x n :=
    funext fun n => (inv_mul_cancel_left₀ hc _).symm
  rw [he]
  exact (bounded k).mul_mem (Bdd.const c⁻¹) (Bdd.integral (x := fun n => c * x n) h)

theorem Bdd.mul (hx : Bdd x) (hy : Bdd y) : Bdd (fun n => x n * y n) :=
  (bounded k).mul_mem hx hy

theorem Bdd.add (hx : Bdd x) (hy : Bdd y) : Bdd (fun n => x n + y n) :=
  (bounded k).add_mem hx hy

theorem Bdd.sum [Fintype I] {z : ℕ → I → k}
    (h : ∀ i, Bdd fun n => z n i) : Bdd (fun n => ∑ i, z n i) := by
  have he : (fun n => ∑ i, z n i) = ∑ i, fun n => z n i := by
    funext n
    rw [Finset.sum_apply]
  rw [he]
  exact (bounded k).sum_mem fun i _ => h i

theorem Bdd.congr (hx : Bdd x) (he : ∀ᶠ n in atTop, x n = y n) : Bdd y := by
  obtain ⟨r,hr⟩ := hx
  refine ⟨r,?_⟩
  filter_upwards [hr,he.filter_mono Nat.hyperfilter_le_atTop] with n hn e
  rwa [← e]

theorem Bdd.lim (hx : Bdd x) : Lim x (reduce k ⟨x,hx⟩) := ⟨hx,rfl⟩
theorem Lim.bdd (h : Lim x a) : Bdd x := h.choose
theorem Lim.unique (hx : Lim x a) (hy : Lim x b) : a = b := hx.choose_spec.symm.trans hy.choose_spec
theorem Lim.const (c : k) : Lim (fun _ => c) (base k c) := ⟨Bdd.const c,rfl⟩
theorem Lim.zero : Lim (fun _ => (0 : k)) 0 := by simpa using Lim.const (0 : k)
theorem Lim.one : Lim (fun _ => (1 : k)) 1 := by simpa using Lim.const (1 : k)

theorem Lim.mul (hx : Lim x a) (hy : Lim y b) : Lim (fun n => x n * y n) (a * b) := by
  obtain ⟨a',rfl⟩ := hx
  obtain ⟨b',rfl⟩ := hy
  exact ⟨a'.mul b',map_mul (reduce k) ⟨x,a'⟩ ⟨y,b'⟩⟩

theorem Lim.add (hx : Lim x a) (hy : Lim y b) : Lim (fun n => x n + y n) (a + b) := by
  obtain ⟨a',rfl⟩ := hx
  obtain ⟨b',rfl⟩ := hy
  exact ⟨a'.add b',map_add (reduce k) ⟨x,a'⟩ ⟨y,b'⟩⟩

theorem Lim.sum [Fintype I] {z : ℕ → I → k} {r : I → Local p}
    (h : ∀ i, Lim (fun n => z n i) (r i)) : Lim (fun n => ∑ i, z n i) (∑ i, r i) := by
  choose hb he using h
  refine ⟨Bdd.sum hb,?_⟩
  rw [← funext he,← map_sum]
  apply congrArg (reduce k)
  ext n
  change (∑ i, z n i) = atIndex n (∑ i, (⟨fun n => z n i,hb i⟩ : bounded k))
  rw [map_sum]
  rfl

theorem Lim.congr (hx : Lim x a) (he : ∀ᶠ n in atTop, x n = y n) (e : a = b) : Lim y b := by
  refine ⟨hx.bdd.congr he,?_⟩
  refine Eq.trans ?_ (hx.choose_spec.trans e)
  exact reduce_eq_of_eventuallyEq ((he.mono fun _ h => h.symm).filter_mono Nat.hyperfilter_le_atTop)

theorem Lim.integral (hx : Lim x a) (he : ∀ᶠ n in atTop, x n ∈ integers p) : 0 ≤ ν p a := by
  rw [← hx.choose_spec]
  exact le_ν_reduce p _ 0 (he.filter_mono Nat.hyperfilter_le_atTop)

end LeanK6.Tower
