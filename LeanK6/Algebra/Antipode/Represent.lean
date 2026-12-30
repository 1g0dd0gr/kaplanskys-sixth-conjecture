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

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

public section

/-!
# The diagonal representing property in §7.2 over a Hopf algebra

A pair of commuting actions A,B models an object of the product category. On H* the
two actions are by precomposition with left multiplication by S(a), and right
multiplication by b, respectively. Evaluation at 1 represents invariant forms. No
semisimplicity or S²=id is used for this universal property.
-/

noncomputable section
namespace LeanK6.TraceBounds.Diagonal

open Coalgebra HopfAlgebra TensorProduct Module

variable {K H R : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  [AddCommGroup R] [Module K R]

theorem right_counit {h : H} (t : Coalgebra.Repr K h (H × H)) :
    ∑ i ∈ t.index, counit (R := K) (t.right i) • t.left i = h := by
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply,
    LinearMap.lsmul_apply, one_smul] using
      congrArg (TensorProduct.lift (LinearMap.lsmul K H).flip) (sum_tmul_counit_eq t)

/-- The translation identity h₁ ⊗ h₂ S(h₃) = h ⊗ 1, with no Sweedler
notation convention implicit in the proof. -/
theorem translate {h : H} (t : Coalgebra.Repr K h (H × H))
    (u : ∀ i, Coalgebra.Repr K (t.left i) (H × H)) :
    ∑ i ∈ t.index, ∑ j ∈ (u i).index,
      (u i).left j ⊗ₜ[K] ((u i).right j * antipode K (t.right i)) = h ⊗ₜ[K] (1 : H) := by
  let v := fun i => Coalgebra.Repr.arbitrary K (t.right i)
  let F := ((LinearMap.mul' K H).comp ((antipode K (A := H)).lTensor H)).lTensor H
  have z := congrArg F (sum_tmul_tmul_eq t u v)
  simp only [F,map_sum,LinearMap.lTensor_tmul,LinearMap.comp_apply,LinearMap.mul'_apply] at z
  rw [z]
  simp only [← TensorProduct.tmul_sum, sum_mul_antipode_eq_smul,
    ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, right_counit]

variable (A B : H →ₐ[K] Module.End K R)

/-- The underlying vector-space action of H ⊗ H. -/
@[expose] def both : H ⊗[K] H →ₗ[K] Module.End K R :=
  (LinearMap.mul' K (Module.End K R)).comp (TensorProduct.map A.toLinearMap B.toLinearMap)

theorem both_tmul (a b : H) (x : R) :
    both A B (a ⊗ₜ[K] b) x = A a (B b x) := by
  rw [both, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

/-- Invariance of a form on R·1 under the diagonal action. -/
@[expose] def Invariant (f : Dual K R) : Prop :=
  ∀ (h : H) (x : R), f (both A B (comul h) x) = counit (R := K) h * f x

theorem sum_form (f : Dual K R) {h : H} (t : Coalgebra.Repr K h (H × H)) (x : R) :
    (∑ i ∈ t.index, f (A (t.left i) (B (t.right i) x))) = f (both A B (comul h) x) := by
  rw [← t.eq]
  simp only [map_sum, LinearMap.sum_apply, both_tmul]

@[expose] def Balanced (f : Dual K R) : Prop :=
  ∀ (a : H) (x : R), f (A a x) = f (B (antipode K a) x)

theorem invariant_iff (f : Dual K R) : Invariant A B f ↔ Balanced A B f := by
  constructor
  · intro hf h x
    let t := Coalgebra.Repr.arbitrary K h
    let u := fun i => Coalgebra.Repr.arbitrary K (t.left i)
    have eq := congrArg (fun y => f (both A B y x)) (translate t u)
    simp only [map_sum, LinearMap.sum_apply, both_tmul, map_one, one_apply_eq_self,
      map_mul, mul_apply_eq_comp] at eq
    rw [← eq]
    unfold Invariant at hf
    simp only [sum_form,hf]
    have z := congrArg (fun a => f (B (antipode K a) x)) (sum_counit_smul t)
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,smul_eq_mul] using z
  · intro hf h x
    let t := Coalgebra.Repr.arbitrary K h
    rw [← sum_form A B f t x]
    unfold Balanced at hf
    simp only [hf]
    simp only [← mul_apply_eq_comp, ← map_mul]
    have z := congrArg (fun a => f (B a x)) (sum_antipode_mul_eq_smul t)
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_one,
      one_apply_eq_self, smul_eq_mul] using z

/-- A map to H* intertwining both actions. -/
@[expose] def Equivariant (g : R →ₗ[K] Dual K H) : Prop :=
  (∀ a x h, g (A a x) h = g x (antipode K a * h)) ∧
  (∀ b x h, g (B b x) h = g x (h * b))

@[expose] def close (g : R →ₗ[K] Dual K H) : Dual K R :=
  (LinearMap.applyₗ (R := K) (1 : H)).comp g

@[expose] def openForm (f : Dual K R) : R →ₗ[K] Dual K H :=
  ((LinearMap.llcomp K R R K f).comp B.toLinearMap).flip

theorem close_apply (g : R →ₗ[K] Dual K H) (x : R) : close g x = g x 1 := rfl

theorem open_apply (f : Dual K R) (x : R) (h : H) :
    openForm B f x h = f (B h x) := rfl

theorem close_invariant (g : R →ₗ[K] Dual K H) (hg : Equivariant A B g) :
    Invariant A B (close g) := by
  apply (invariant_iff A B _).mpr
  intro a x
  rw [close_apply,close_apply,hg.1,hg.2,mul_one,one_mul]

theorem open_equivariant (ab : ∀ a b, Commute (A a) (B b)) (f : Dual K R)
    (hf : Invariant A B f) : Equivariant A B (openForm B f) := by
  have bal := (invariant_iff A B f).mp hf
  constructor
  · intro a x h
    rw [open_apply,open_apply,← mul_apply_eq_comp,← (ab a h).eq,
      mul_apply_eq_comp,bal,map_mul,mul_apply_eq_comp]
  · intro b x h
    rw [open_apply,open_apply,map_mul,mul_apply_eq_comp]

theorem close_open (f : Dual K R) : close (openForm B f) = f := by
  ext x
  rw [close_apply,open_apply,map_one,one_apply_eq_self]

theorem open_close (g : R →ₗ[K] Dual K H) (hg : Equivariant A B g) :
    openForm B (close g) = g := by
  ext x h
  rw [open_apply,close_apply,hg.2,one_mul]

/-- Evaluation at 1 gives the required bijection, with the inverse
f ↦ (x ↦ (h ↦ f((1 ⊠ h)x))). -/
@[expose] def represent (ab : ∀ a b, Commute (A a) (B b)) :
    {g : R →ₗ[K] Dual K H // Equivariant A B g} ≃
      {f : Dual K R // Invariant A B f} where
  toFun g := ⟨close g.val, close_invariant A B _ g.property⟩
  invFun f := ⟨openForm B f.val, open_equivariant A B ab _ f.property⟩
  left_inv g := Subtype.ext (open_close A B _ g.property)
  right_inv f := Subtype.ext (close_open B f.val)

@[expose] def source : Submodule K (R →ₗ[K] Dual K H) where
  carrier := {g | Equivariant A B g}
  add_mem' := by
    intro x y hx hy
    change Equivariant _ _ x at hx
    change Equivariant _ _ y at hy
    constructor
    · intro a v h
      simp only [LinearMap.add_apply,hx.1,hy.1]
    · intro b v h
      simp only [LinearMap.add_apply,hx.2,hy.2]
  zero_mem' := by constructor <;> intros <;> rfl
  smul_mem' := by
    intro c x hx
    change Equivariant _ _ x at hx
    constructor
    · intro a v h
      simp only [LinearMap.smul_apply,hx.1]
    · intro b v h
      simp only [LinearMap.smul_apply,hx.2]

@[expose] def target : Submodule K (Dual K R) where
  carrier := {f | Invariant A B f}
  add_mem' := by
    intro f g hf hg
    change Invariant _ _ f at hf
    change Invariant _ _ g at hg
    intro h v
    simp only [LinearMap.add_apply,hf h,hg h,mul_add]
  zero_mem' := by intro h v; simp only [LinearMap.zero_apply,mul_zero]
  smul_mem' := by
    intro c f hf
    change Invariant _ _ f at hf
    intro h v
    simp only [LinearMap.smul_apply,hf h,smul_eq_mul,mul_left_comm]

@[expose] def representLinear (ab : ∀ a b, Commute (A a) (B b)) : source A B ≃ₗ[K] target A B where
  toEquiv := represent A B ab
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For the tensor U* ⊠ U acting on the diagonal, evaluate the
representing morphism on pure inputs. The only premises on the
input objects are the coproduct action on the right factor, the
evaluation formula at the unit, and equivariance of the morphism.
The conclusion is right multiplication in H* by a matrix coefficient. -/
theorem action_coefficient {U : Type*} [AddCommGroup U] [Module K U]
    (ρ : H →ₐ[K] Module.End K U)
    (tensor : Dual K U → Dual K H → U → R)
    (act : ∀ (η : Dual K U) (l : Dual K H) (v : U) (h : H),
      B h (tensor η l v) =
        ∑ j ∈ (ℛ K h).index,
          tensor η (l.comp ((LinearMap.mul K H).flip ((ℛ K h).left j)))
            (ρ ((ℛ K h).right j) v))
    (g : R →ₗ[K] Dual K H) (hg : Equivariant A B g)
    (ev : ∀ η l v, close g (tensor η l v) = l 1 * η v)
    (η : Dual K U) (l : Dual K H) (v : U) (h : H) :
    g (tensor η l v) h =
      ∑ j ∈ (ℛ K h).index, l ((ℛ K h).left j) * η (ρ ((ℛ K h).right j) v) := by
  have ht : g (tensor η l v) h = close g (B h (tensor η l v)) := by
    rw [close_apply, hg.2, one_mul]
  rw [ht,act,map_sum]
  simp only [ev,LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.mul_apply',one_mul]

/-- The invariant evaluation on pure tensors determines a unique equivariant map with the
specified evaluation at the unit. -/
theorem exists_action {U : Type*} [AddCommGroup U] [Module K U]
    (ab : ∀ a b, Commute (A a) (B b)) (ρ : H →ₐ[K] Module.End K U)
    (tensor : Dual K U → Dual K H → U → R)
    (act : ∀ (η : Dual K U) (l : Dual K H) (v : U) (h : H),
      B h (tensor η l v) =
        ∑ j ∈ (ℛ K h).index,
          tensor η (l.comp ((LinearMap.mul K H).flip ((ℛ K h).left j)))
            (ρ ((ℛ K h).right j) v))
    (f : Dual K R) (hf : Invariant A B f)
    (ev : ∀ η l v, f (tensor η l v) = l 1 * η v) :
    ∃! g : R →ₗ[K] Dual K H, Equivariant A B g ∧ close g = f ∧
      ∀ η l v h, g (tensor η l v) h =
        ∑ j ∈ (ℛ K h).index, l ((ℛ K h).left j) * η (ρ ((ℛ K h).right j) v) := by
  have hg := open_equivariant A B ab f hf
  refine ⟨openForm B f, ⟨hg,close_open B f,?_⟩,?_⟩
  · exact action_coefficient A B ρ tensor act _ hg (by rw [close_open]; exact ev)
  · rintro g ⟨heg,he,_⟩
    rw [← he,open_close A B g heg]

end LeanK6.TraceBounds.Diagonal
