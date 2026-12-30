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

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4000

namespace LeanK6.ColoredSpheres.Orbit.Balanced
open Module TensorProduct
open scoped TensorProduct Classical

variable {k B M N I J : Type*} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

section
variable (I) (μ : B →ₐ[k] End k M)

def relations : Submodule k ((I → B) ⊗[k] M) :=
  Submodule.span k {z | ∃ (a : I → B) (b : B) (m : M),
    ((fun i => a i * b) ⊗ₜ[k] m) - (a ⊗ₜ[k] μ b m) = z}

abbrev Product := ((I → B) ⊗[k] M) ⧸ relations I μ

def pure (a : I → B) (m : M) : Product I μ := (relations I μ).mkQ (a ⊗ₜ[k] m)

theorem balanced (a : I → B) (b : B) (m : M) :
    pure I μ (fun i => a i * b) m = pure I μ a (μ b m) :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a,b,m,rfl⟩)

@[elab_as_elim]
theorem induction {P : Product I μ → Prop} (intro : ∀ a m, P (pure I μ a m))
    (add : ∀ x y, P x → P y → P (x+y)) (z : Product I μ) : P z := by
  obtain ⟨z,rfl⟩ := (relations I μ).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul a m => exact intro a m
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

def evaluate : (I → B) ⊗[k] M →ₗ[k] I → M :=
  LinearMap.pi fun i => TensorProduct.lift (μ.toLinearMap.comp (LinearMap.proj i))

theorem evaluate_tmul (a : I → B) (m : M) (i : I) :
    evaluate I μ (a ⊗ₜ[k] m) i = μ (a i) m := rfl

def collapse : Product I μ →ₗ[k] I → M :=
  (relations I μ).liftQ (evaluate I μ) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,m,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
    funext i
    rw [evaluate_tmul,evaluate_tmul,map_mul]
    rfl)

theorem collapse_pure (a : I → B) (m : M) (i : I) :
    collapse I μ (pure I μ a m) i = μ (a i) m := rfl

variable [Fintype I]

def expand : (I → M) →ₗ[k] Product I μ :=
  ∑ i, (relations I μ).mkQ.comp
    (((TensorProduct.mk k (I → B) M) (Pi.single i 1)).comp (LinearMap.proj i))

theorem expand_apply (m : I → M) :
    expand I μ m = ∑ i, pure I μ (Pi.single i 1) (m i) := by
  rw [expand,LinearMap.sum_apply]
  rfl

theorem collapse_expand (m : I → M) : collapse I μ (expand I μ m) = m := by
  rw [expand_apply,map_sum]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · rw [collapse_pure,Pi.single_eq_same,map_one]; rfl
  · intro j _ h
    rw [collapse_pure,Pi.single_eq_of_ne (Ne.symm h),map_zero]
    rfl
  · simp

theorem expand_collapse (z : Product I μ) : expand I μ (collapse I μ z) = z := by
  induction z using induction I μ with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | intro a m =>
    rw [expand_apply]
    simp only [collapse_pure,← balanced]
    unfold pure
    rw [← map_sum,← TensorProduct.sum_tmul]
    have h : (∑ i, fun j => (Pi.single i 1 : I → B) j * a i) = a := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [h]

def free : Product I μ ≃ₗ[k] (I → M) :=
  LinearEquiv.ofLinearMap (collapse I μ) (expand I μ)
    (LinearMap.ext (collapse_expand I μ)) (LinearMap.ext (expand_collapse I μ))

theorem free_pure (a : I → B) (m : M) (i : I) :
    free I μ (pure I μ a m) i = μ (a i) m := rfl

end

def RightLinear (f : (I → B) →ₗ[k] J → B) : Prop :=
  ∀ a b, f (fun i => a i * b) = fun j => f a j * b

def LeftLinear (μ : B →ₐ[k] End k M) (ν : B →ₐ[k] End k N) (g : M →ₗ[k] N) : Prop :=
  ∀ b m, g (μ b m) = ν b (g m)

variable {μ : B →ₐ[k] End k M} {ν : B →ₐ[k] End k N}
  {f : (I → B) →ₗ[k] J → B} {g : M →ₗ[k] N}

def tensor (hf : RightLinear f) (hg : LeftLinear μ ν g) : Product I μ →ₗ[k] Product J ν :=
  (relations I μ).mapQ (relations J ν) (TensorProduct.map f g) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,m,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,map_sub,TensorProduct.map_tmul,
      TensorProduct.map_tmul,hf,hg]
    exact Submodule.subset_span ⟨f a,b,g m,rfl⟩)

theorem tensor_pure (hf : RightLinear f) (hg : LeftLinear μ ν g) (a : I → B) (m : M) :
    tensor hf hg (pure I μ a m) = pure J ν (f a) (g m) := rfl

theorem right_id : RightLinear (LinearMap.id : (I → B) →ₗ[k] I → B) := fun _ _ => rfl
theorem left_id (μ : B →ₐ[k] End k M) : LeftLinear μ μ LinearMap.id := fun _ _ => rfl

theorem tensor_left_free [Fintype I] (hg : LeftLinear μ ν g) (z : Product I μ) (i : I) :
    free I ν (tensor right_id hg z) i = g (free I μ z i) := by
  induction z using induction I μ with
  | add x y hx hy => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hx,hy,map_add]
  | intro a m => rw [tensor_pure,free_pure,free_pure,hg]; rfl

theorem tensor_left_injective [Fintype I] (hg : LeftLinear μ ν g) (hinj : Function.Injective g) :
    Function.Injective (tensor (right_id (I := I)) hg) := by
  intro x y h
  apply (free I μ).injective
  funext i
  apply hinj
  rw [← tensor_left_free hg,← tensor_left_free hg,h]

theorem tensor_right_free {S : Type*} [Fintype I] [Fintype J] (hf : RightLinear f)
    (e : M ≃ₗ[k] (S → B)) (he : ∀ b m s, e (μ b m) s = b * e m s)
    (z : Product I μ) (s : S) :
    (fun j => e (free J μ (tensor hf (left_id μ) z) j) s) =
      f (fun i => e (free I μ z i) s) := by
  induction z using induction I μ with
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply]
    rw [show (fun i => e (free I μ x i) s + e (free I μ y i) s) =
      (fun i => e (free I μ x i) s) + (fun i => e (free I μ y i) s) from rfl,
      map_add,← hx,← hy]
    rfl
  | intro a m =>
    rw [tensor_pure]
    simp only [free_pure,LinearMap.id_apply,he]
    exact (hf a (e m s)).symm

theorem tensor_right_injective {S : Type*} [Fintype I] [Fintype J] (hf : RightLinear f)
    (hinj : Function.Injective f) (e : M ≃ₗ[k] (S → B))
    (he : ∀ b m s, e (μ b m) s = b * e m s) :
    Function.Injective (tensor hf (left_id μ)) := by
  intro x y h
  apply (free I μ).injective
  funext i
  apply e.injective
  funext s
  have eq := tensor_right_free hf e he x s
  rw [h,tensor_right_free hf e he] at eq
  exact congrFun (hinj eq.symm) i

theorem tensor_factor (hf : RightLinear f) (hg : LeftLinear μ ν g) (z : Product I μ) :
    tensor hf hg z = tensor hf (left_id ν) (tensor right_id hg z) := by
  induction z using induction I μ with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | intro a m => rfl

theorem tensor_injective {S : Type*} [Fintype I] [Fintype J] (hf : RightLinear f)
    (hg : LeftLinear μ ν g) (hi : Function.Injective f) (hj : Function.Injective g)
    (e : N ≃ₗ[k] (S → B)) (he : ∀ b m s, e (ν b m) s = b * e m s) :
    Function.Injective (tensor hf hg) := by
  intro x y h
  rw [tensor_factor hf hg x,tensor_factor hf hg y] at h
  exact tensor_left_injective hg hj (tensor_right_injective hf hi e he h)

end LeanK6.ColoredSpheres.Orbit.Balanced
end
