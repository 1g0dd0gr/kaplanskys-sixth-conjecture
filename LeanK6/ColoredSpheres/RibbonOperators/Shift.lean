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

public import LeanK6.ColoredSpheres.RibbonOperators.Force
public import LeanK6.ColoredSpheres.RibbonOperators.Eigen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # A nontrivial equivariant shift on the tail -/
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

structure Shift (N a : ℕ) (f : Module.End k A) : Prop where
  maps : ∀ n ≥ N, ∀ x ∈ W ^ n, f x ∈ W ^ (n+a)
  onto : ∀ n ≥ N, ∀ y ∈ W ^ (n+a), ∃ x ∈ W ^ n, f x = y
  kernel : ∀ n ≥ N, ∀ x ∈ W ^ n, f x = 0 → x = 0
  act : ∀ n ≥ N, ∀ x ∈ W ^ n, ∀ g, f (ρ g x) = ρ g (f x)
  right : ∀ n ≥ N, ∀ x ∈ W ^ n, ∀ y, f (x*y) = f x * y

variable {ρ δ W} {I : Type*} [Fintype I] {x : I → A} {s : Finset I}
  {T : Crossing k J} [CharZero k]

theorem Minimal.homogeneous (H : Minimal ρ x s) (G : Generated ρ δ W)
    {d : I → ℕ} (hx : ∀ i, x i ∈ W ^ d i) {i : I} (hi : i ∈ s)
    {b : I → A} (hb : b ∈ relations ρ x s) {n : ℕ} (h : b i ∈ W ^ n)
    (j : I) (m : ℕ) (he : d i + n = d j + m) :
    b j ∈ W ^ m := by
  have h' := rel_scale G.commute (d:=d) (x:=x) (fun l => G.power _ _ (hx l)) hb
  have h₁ := (relations ρ x s).smul_mem ((2:k)^(d i + n)) hb
  have e : (fun l => (2:k)^d l • δ (b l)) = (2:k)^(d i + n) • b := by
    apply H.unique hi h' h₁
    simp only [Pi.smul_apply,G.power n _ h,smul_smul,pow_add]
  have E := congrFun e j
  rw [Pi.smul_apply,he,pow_add,mul_smul] at E
  exact G.recover (smul_right_injective _ (pow_ne_zero (d j) (show (2:k) ≠ 0 by norm_num)) E)

theorem shift_exists [Module.Finite k J] [Nontrivial A]
    (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J))) :
    ∃ (N a : ℕ) (f : Module.End k A), 0 < a ∧ Shift ρ W N a f := by
  obtain ⟨l,x,d,s,hx,H,i,hi,j,hj,hlt⟩ := find_pair G hn hp hb hs
  obtain ⟨r,hr,hr'⟩ := H.section_exists hi
  let f := (LinearMap.proj j).comp r
  have f_eq (b : Fin l → A) (h : b ∈ relations ρ x s) : f (b i) = b j := by
    change (r (b i)) j = _
    rw [hr' b h]
  have hgi := good_image G hs hx s i
  have hgj := good_image G hs hx s j
  obtain ⟨u,hu⟩ := hp _ hgi (H.nonzero hi)
  obtain ⟨v,hv⟩ := hp _ hgj (H.nonzero hj)
  refine ⟨u+v,d i-d j,f,by omega,?_⟩
  constructor
  · intro n hn' z hz
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb']
    exact H.homogeneous G hx hi hb' hz j _ (by omega)
  · intro n hn' z hz
    obtain ⟨b,hb',e⟩ := hgj.tail hv (n+(d i-d j)) (by omega) hz
    change b j = z at e
    subst z
    exact ⟨b i,H.homogeneous G hx hj hb' hz i n (by omega),f_eq b hb'⟩
  · intro n hn' z hz h₀
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb'] at h₀
    rw [H.2 j hj b hb' h₀]; rfl
  · intro n hn' z hz g
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb']
    exact f_eq _ (rel_hopf G.compat hs hb' g)
  · intro n hn' z hz y
    obtain ⟨b,hb',e⟩ := hgi.tail hu n (by omega) hz
    change b i = z at e
    subst z
    rw [f_eq b hb']
    exact f_eq _ (rel_right hb' y)

end Tails
end LeanK6.ColoredSpheres.Braid


