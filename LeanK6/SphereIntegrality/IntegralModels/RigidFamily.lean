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

public import LeanK6.SphereIntegrality.IntegralModels.Gauge
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.GroupTheory.Finiteness

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Module

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {Γ K S ι : Type*} [Group Γ] [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι]

def MatrixRigid (A : Γ →* Matrix ι ι K) (t : Set Γ) : Prop :=
  ∀ b : Γ → Matrix ι ι K, (∀ g h, b (g * h) = b g * A h + A g * b h) →
    (∀ g ∈ t, ∃ m : ℕ, 0 < m ∧ b (g ^ m) = 0) →
    ∃ X, ∀ g, b g = X * A g - A g * X

variable {J : Type*}

def delta (a : J → Γ) (A Y : Γ →* Matrix ι ι S) :
    (ι × ι → S) →ₗ[S] (J × ι × ι → S) where
  toFun x j :=
    let X := Matrix.of (fun i k => x (i,k))
    (X * A (a j.1) - Y (a j.1) * X) j.2.1 j.2.2
  map_add' x y := by
    have eq : Matrix.of (fun i k => (x + y) (i,k)) =
        Matrix.of (fun i k => x (i,k)) + Matrix.of (fun i k => y (i,k)) := rfl
    funext j
    dsimp only
    rw [eq,add_mul,mul_add,add_sub_add_comm]
    rfl
  map_smul' r x := by
    have eq : Matrix.of (fun i k => (r • x) (i,k)) =
        r • Matrix.of (fun i k => x (i,k)) := rfl
    funext j
    dsimp only
    rw [eq,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
    rfl

def constants (S : Type*) [CommRing S] [Algebra K S] (A : Γ →* Matrix ι ι K) :
    Γ →* Matrix ι ι S :=
  (algebraMap K S).mapMatrix.toMonoidHom.comp A

theorem constants_apply (A : Γ →* Matrix ι ι K) (g : Γ) (i j : ι) :
    constants S A g i j = algebraMap K S (A g i j) := rfl

variable (e : S →ₐ[K] K) (A : Γ →* Matrix ι ι K) (Y : Γ →* Matrix ι ι S)

theorem delta_specialise (a : J → Γ) (hy : ∀ g, (Y g).map e = A g) (x : ι × ι → S) :
    e ∘ delta a (constants S A) Y x = delta a A A (e ∘ x) := by
  funext j
  let X := Matrix.of (fun i k => x (i,k))
  have h (g : Γ) : (constants S A g).map e = A g := by
    ext; simp [constants_apply]
  change (X * constants S A (a j.1) - Y (a j.1) * X).map e j.2.1 j.2.2 = _
  rw [Matrix.map_sub e (map_sub e),Matrix.map_mul,Matrix.map_mul,h,hy]
  rfl

theorem choose_gauge (a : J → Γ) [Fintype J] (hy : ∀ g, (Y g).map e = A g) :
    ∃ X : Matrix ι ι S, X.map e = 1 ∧
      ∀ f : S →ₗ[K] K, (∃ Z : Matrix ι ι K, ∀ g,
        (X * constants S A g - Y g * X).map f = Z * A g - A g * Z) →
        ∀ j, (X * constants S A (a j) - Y (a j) * X).map f = 0 := by
  classical
  let i0 := fun i : ι × ι => (1 : Matrix ι ι K) i.1 i.2
  have h : delta a A A i0 = 0 := by
    funext j
    change ((1 : Matrix ι ι K) * A (a j.1) - A (a j.1) * (1 : Matrix ι ι K) : Matrix ι ι K) j.2.1 j.2.2 = 0
    rw [one_mul,mul_one,sub_self]; rfl
  obtain ⟨x,hx,hzero⟩ := normalise e (delta a A A) (delta a (constants S A) Y)
    (delta_specialise e A Y a hy) i0 h
  let X := Matrix.of (fun i k => x (i,k))
  refine ⟨X, ?_, fun f h => ?_⟩
  · ext i k
    exact congrFun hx (i,k)
  obtain ⟨Z,hZ⟩ := h
  have mem : f ∘ delta a (constants S A) Y x ∈ LinearMap.range (delta a A A) := by
    refine ⟨fun i => Z i.1 i.2, ?_⟩
    funext j
    exact congrArg (fun T : Matrix ι ι K => T j.2.1 j.2.2) (hZ (a j.1)).symm
  intro j
  ext i k
  exact congrFun (hzero f mem) (j,i,k)

theorem delta_mul (X : Matrix ι ι S) (g h : Γ) :
    X * constants S A (g*h) - Y (g*h) * X =
    (X * constants S A g - Y g * X) * constants S A h +
      Y g * (X * constants S A h - Y h * X) := by
  rw [_root_.map_mul,_root_.map_mul,sub_mul,mul_sub,← mul_assoc,
    ← mul_assoc (Y g) X,← mul_assoc (Y g) (Y h)]
  abel

theorem mem_of_generators (a : J → Γ) (gen : Submonoid.closure (Set.range a) = ⊤)
    (X : Matrix ι ι S) (N : Ideal S)
    (h : ∀ j i k, (X * constants S A (a j) - Y (a j) * X) i k ∈ N) :
    ∀ g i k, (X * constants S A g - Y g * X) i k ∈ N := by
  intro g
  have hg : g ∈ Submonoid.closure (Set.range a) := gen.symm ▸ Submonoid.mem_top _
  induction hg using Submonoid.closure_induction with
  | mem g hg => obtain ⟨j,rfl⟩ := hg; exact h j
  | one => simp
  | mul g h _ _ ih il =>
    intro i k
    rw [delta_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact N.add_mem (N.sum_mem fun j _ => N.mul_mem_right _ (ih i j))
      (N.sum_mem fun j _ => N.mul_mem_left _ (il j k))

theorem map_mixed (hy : ∀ g, (Y g).map e = A g) (N : Ideal S)
    (f : S →ₗ[K] K) (hf : ∀ z ∈ RingHom.ker e.toRingHom * N, f z = 0)
    (X : Matrix ι ι S) (mem : ∀ g i k, (X * constants S A g - Y g * X) i k ∈ N) :
    let b := fun g => (X * constants S A g - Y g * X).map f
    ∀ g h, b (g*h) = b g * A h + A g * b h := by
  let U := fun g => X * constants S A g - Y g * X
  have left (g h : Γ) : (Y g * U h).map f = A g * (U h).map f := by
    ext i j
    rw [Matrix.map_apply,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have d : Y g i k - algebraMap K S (A g i k) ∈ RingHom.ker e.toRingHom := by
      change e (Y g i k - algebraMap K S (A g i k)) = 0
      rw [map_sub, AlgHom.commutes, sub_eq_zero]
      exact congrArg (fun T : Matrix ι ι K => T i k) (hy g)
    have m := hf _ (Ideal.mul_mem_mul d (mem h k j))
    rw [sub_mul,map_sub,← Algebra.smul_def,map_smul,smul_eq_mul,sub_eq_zero] at m
    exact m
  have right (g h : Γ) : (U g * constants S A h).map f = (U g).map f * A h := by
    ext i j
    rw [Matrix.map_apply,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [constants_apply,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    rfl
  intro b g h
  dsimp only [b]
  rw [delta_mul, Matrix.map_add f (map_add f)]
  exact congrArg₂ (· + ·) (right g h) (left g h)

end SphereIntegrality
end
