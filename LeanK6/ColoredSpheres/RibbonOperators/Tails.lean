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

public import LeanK6.ColoredSpheres.RibbonOperators.Induced
public import LeanK6.ColoredSpheres.BarComplex.Orbit
public import Mathlib.RingTheory.Finiteness.Subalgebra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Stable tails in a finitely generated braided algebra -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable (ρ : J →ₐ[k] Module.End k A) (δ : A →ₐ[k] A) (W : Submodule k A)

def Stable (U : Submodule k A) : Prop := ∀ g x, x ∈ U → ρ g x ∈ U

structure Good (U : Submodule k A) : Prop where
  stable : Stable ρ U
  scale : ∀ x ∈ U, δ x ∈ U
  right : ∀ x ∈ U, ∀ y, x * y ∈ U

structure Generated : Prop where
  fg : W.FG
  stable : Stable ρ W
  degree : ∀ x ∈ W, δ x = (2:k) • x
  total : (⨆ n : ℕ, W ^ n) = ⊤
  commute : ∀ g x, δ (ρ g x) = ρ g (δ x)
  compat : MultActionCompat ρ
  unit : Channel.UnitAction ρ

def NoTail (U : Submodule k A) : Prop := ∀ n : ℕ, ¬ W ^ n ≤ U

def SimpleTail : Prop := ∀ U, Good ρ δ U → U ≠ ⊥ → ∃ n : ℕ, W ^ n ≤ U

variable {ρ δ W} {U V : Submodule k A}

theorem Stable.mul (hU : Stable ρ U) (hV : Stable ρ V) (hm : MultActionCompat ρ) :
    Stable ρ (U * V) := by
  intro g x hx
  suffices h : U * V ≤ (U * V).comap (ρ g) from h hx
  rw [Submodule.mul_le]
  intro x hx y hy
  rw [Submodule.mem_comap,hm]
  exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (hU _ _ hx) (hV _ _ hy)

theorem Stable.cross {T : Crossing k J} (hU : Stable ρ U) (hV : Stable ρ V)
    (hb : Channel.Braided ρ T) : U * V ≤ V * U := by
  rw [Submodule.mul_le]
  intro x hx y hy
  rw [hb _ _]
  exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (hV _ _ hy) (hU _ _ hx)

theorem Good.left {T : Crossing k J} (hU : Good ρ δ U) (hb : Channel.Braided ρ T)
    (x y : A) (hy : y ∈ U) : x*y ∈ U := by
  rw [hb _ _]
  exact U.sum_mem fun i _ => hU.right _ (hU.stable _ _ hy) _

theorem Good.tail (hU : Good ρ δ U) {n : ℕ} (h : W ^ n ≤ U) (m : ℕ) (hm : n ≤ m) :
    W ^ m ≤ U := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,Submodule.mul_le]
  exact fun x hx y _ => hU.right x (h hx) y

theorem Generated.pow (G : Generated ρ δ W) (n : ℕ) : Stable ρ (W ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro g x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hx
    rw [Algebra.algebraMap_eq_smul_one,map_smul,G.unit]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.one_le.mp le_rfl))
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul G.stable G.compat

theorem Generated.power (G : Generated ρ δ W) (n : ℕ) :
    ∀ x ∈ W ^ n, δ x = (2:k)^n • x := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hx
    rw [AlgHom.commutes,one_smul]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    suffices H : W ^ n * W ≤ LinearMap.ker (δ.toLinearMap - ((2:k)^n*2) • LinearMap.id) by
      intro z hz
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (H hz))
    rw [Submodule.mul_le]
    intro x hx y hy
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      sub_eq_zero,AlgHom.toLinearMap_apply,map_mul,ih x hx,G.degree y hy,
      Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]

end Tails
end LeanK6.ColoredSpheres.Braid


