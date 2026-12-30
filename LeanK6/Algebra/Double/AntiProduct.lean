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

public import LeanK6.Algebra.Double.Presented

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Closure of either antipode equation under products. -/
noncomputable section
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField
open scoped TensorProduct

namespace Anti
variable {K B : Type*} [Field K] [Ring B] [Algebra K B]
  (S : B →ₗ[K] B) (hm : ∀ a b, S (a*b) = S b * S a)

def l : B ⊗[K] B →ₗ[K] B := (LinearMap.mul' K B).comp (S.rTensor B)
def r : B ⊗[K] B →ₗ[K] B := (LinearMap.mul' K B).comp (S.lTensor B)

theorem l_tmul (a b : B) : l S (a ⊗ₜ[K] b) = S a * b := by
  simp only [l,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearMap.mul'_apply]

theorem r_tmul (a b : B) : r S (a ⊗ₜ[K] b) = a * S b := by
  simp only [r,LinearMap.comp_apply,LinearMap.lTensor_tmul,LinearMap.mul'_apply]

include hm in
theorem l_right (u : B ⊗[K] B) (a b : B) :
    l S (u * (a ⊗ₜ[K] b)) = S a * l S u * b := by
  induction u with
  | tmul i j => simp only [Algebra.TensorProduct.tmul_mul_tmul,l_tmul,hm,mul_assoc]
  | add i j hi hj => rw [add_mul,map_add,hi,hj,map_add,mul_add,add_mul]

include hm in
theorem r_left (v : B ⊗[K] B) (a b : B) :
    r S ((a ⊗ₜ[K] b) * v) = a * r S v * S b := by
  induction v with
  | tmul i j => simp only [Algebra.TensorProduct.tmul_mul_tmul,r_tmul,hm,mul_assoc]
  | add i j hi hj => rw [mul_add,map_add,hi,hj,map_add,mul_add,add_mul]

include hm in
theorem l_mul (u v : B ⊗[K] B) {a : K} (hu : l S u = algebraMap K B a) :
    l S (u*v) = algebraMap K B a * l S v := by
  induction v with
  | tmul i j => rw [l_right S hm,hu,l_tmul,← Algebra.commutes,mul_assoc]
  | add i j hi hj => rw [mul_add,map_add,hi,hj,map_add,mul_add]

include hm in
theorem r_mul (u v : B ⊗[K] B) {a : K} (hv : r S v = algebraMap K B a) :
    r S (u*v) = r S u * algebraMap K B a := by
  induction u with
  | tmul i j => rw [r_left S hm,hv,r_tmul,mul_assoc,mul_assoc,Algebra.commutes]
  | add i j hi hj => rw [add_mul,map_add,hi,hj,map_add,add_mul]

end Anti

namespace Leg
open Algebra.TensorProduct
variable {K ι B : Type*} [Field K] [Ring B] [Algebra K B] {p q : ι → B}

structure Generates (K : Type*) [Field K] [Algebra K B] (p q : ι → B) : Prop where
  induct : ∀ {m : B → Prop},
    (∀ c, m (algebraMap K B c)) → (∀ i, m (p i)) → (∀ i, m (q i)) →
      (∀ u v, m u → m v → m (u*v)) → (∀ u v, m u → m v → m (u+v)) → ∀ z, m z

variable (G : Generates K p q)
include G

theorem Generates.ext {C : Type*} [Ring C] [Algebra K C] {f g : B →ₐ[K] C}
    (r : ∀ i, f (p i) = g (p i)) (a : ∀ i, f (q i) = g (q i)) : f = g := by
  apply AlgHom.ext
  refine G.induct (m := fun z => f z = g z) ?_ r a ?_ ?_
  · intro c; rw [AlgHom.commutes,AlgHom.commutes]
  · intro u v h k; rw [map_mul,map_mul,h,k]
  · intro u v h k; rw [map_add,map_add,h,k]

variable (D : B →ₐ[K] B ⊗[K] B) (E : B →ₐ[K] K)
  (S : B →ₗ[K] B) (hm : ∀ a b : B, S (a*b) = S b * S a)
  (ho : S 1 = 1)

include hm ho in
theorem lift_left
    (r : ∀ i, Anti.l S (D (p i)) = algebraMap K B (E (p i)))
    (a : ∀ i, Anti.l S (D (q i)) = algebraMap K B (E (q i))) :
    ∀ z, Anti.l S (D z) = algebraMap K B (E z) := by
  refine G.induct (m := fun z => Anti.l S (D z) = algebraMap K B (E z)) ?_ r a ?_ ?_
  · intro c
    have he : Anti.l S 1 = 1 := by rw [one_def,Anti.l_tmul,ho,one_mul]
    rw [D.commutes,E.commutes,Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, he,Algebra.algebraMap_eq_smul_one]
  · intro u v h k
    rw [map_mul,Anti.l_mul S hm _ _ h,k,map_mul,map_mul]
  · intro u v h k
    rw [map_add,map_add,h,k,map_add,map_add]

include hm ho in
theorem lift_right
    (r : ∀ i, Anti.r S (D (p i)) = algebraMap K B (E (p i)))
    (a : ∀ i, Anti.r S (D (q i)) = algebraMap K B (E (q i))) :
    ∀ z, Anti.r S (D z) = algebraMap K B (E z) := by
  refine G.induct (m := fun z => Anti.r S (D z) = algebraMap K B (E z)) ?_ r a ?_ ?_
  · intro c
    have he : Anti.r S 1 = 1 := by rw [one_def,Anti.r_tmul,ho,one_mul]
    rw [D.commutes,E.commutes,Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, he,Algebra.algebraMap_eq_smul_one]
  · intro u v h k
    rw [map_mul,Anti.r_mul S hm _ _ k,h,map_mul,map_mul]
  · intro u v h k
    rw [map_add,map_add,h,k,map_add,map_add]

include hm ho in
theorem lift_invol
    (r : ∀ i, S (S (p i)) = p i)
    (a : ∀ i, S (S (q i)) = q i) : Function.Involutive S := by
  refine G.induct (m := fun z => S (S z) = z) ?_ r a ?_ ?_
  · intro c; rw [Algebra.algebraMap_eq_smul_one,map_smul,ho,map_smul,ho]
  · intro u v h k; rw [hm,hm,h,k]
  · intro u v h k; rw [map_add,map_add,h,k]

end Leg
end LeanK6.Power.Half.Double
