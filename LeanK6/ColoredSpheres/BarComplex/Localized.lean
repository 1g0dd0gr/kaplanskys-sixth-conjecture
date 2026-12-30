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

public import LeanK6.ColoredSpheres.BarComplex.DenLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Clearing a local separability element

The two outer actions are compared on the entire finite module B.
After clearing a second denominator for the product, their common
value gives a bimodule section up to a scalar outside the given prime.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.ColoredSpheres.Bar
variable {R D B A : Type*} [CommRing R] [CommRing D] [Algebra R D]
  [Ring B] [Algebra R B] [Ring A] [Algebra R A] [Algebra D A] [IsScalarTower R D A]

def leftOuter (z : B ⊗[R] B) : B →ₗ[R] B ⊗[R] B :=
  (TensorProduct.AlgebraTensorModule.rTensor R B).comp (LinearMap.mul R B) |>.flip <| z

def rightOuter (z : B ⊗[R] B) : B →ₗ[R] B ⊗[R] B :=
  { toFun x := (mulRight R x).lTensor B z
    map_add' := by
      intro x y
      induction z using TensorProduct.inductionOn with
      | tmul b c => simp [mul_add,TensorProduct.tmul_add]
      | add b c hb hc => rw [map_add,map_add,map_add,hb,hc,add_add_add_comm]
    map_smul' := by
      intro r x
      induction z using TensorProduct.inductionOn with
      | tmul b c =>
        rw [RingHom.id_apply,lTensor_tmul,lTensor_tmul,mulRight_apply,
          mulRight_apply,mul_smul_comm,smul_tmul',TensorProduct.smul_tmul]
      | add b c hb hc => rw [map_add,map_add,hb,hc,smul_add] }

theorem outerLeft (z : B ⊗[R] B) (x : B) :
    leftOuter z x = (mulLeft R x).rTensor B z := rfl

theorem outerRight (z : B ⊗[R] B) (x : B) :
    rightOuter z x = (mulRight R x).lTensor B z := rfl

variable (S : Submonoid R) [IsLocalization S D]
  (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap] [Module.Finite R B]

include j in
theorem clearSplit (σ : SplitMul D A) :
    ∃ (a : S) (z : B ⊗[R] B), leftOuter z = rightOuter z ∧ mul' R B z = (a:R) • (1:B) := by
  obtain ⟨q,hq,h⟩ := localTensor (D := D) S j.toLinearMap
  change ∀ x y : B, q (x ⊗ₜ[R] y) = j x ⊗ₜ[D] j y at h
  have hl (z : B ⊗[R] B) (x : B) :
      q (leftOuter z x) = leftOuter (q z) (j x) := by
    rw [outerLeft,outerLeft]
    induction z using TensorProduct.inductionOn with
    | add b c hb hc => simp only [map_add,hb,hc]
    | tmul b c => rw [rTensor_tmul,h,h,rTensor_tmul,mulLeft_apply,mulLeft_apply,map_mul]
  have hr (z : B ⊗[R] B) (x : B) :
      q (rightOuter z x) = rightOuter (q z) (j x) := by
    rw [outerRight,outerRight]
    induction z using TensorProduct.inductionOn with
    | add b c hb hc => simp only [map_add,hb,hc]
    | tmul b c => rw [lTensor_tmul,h,h,lTensor_tmul,mulRight_apply,mulRight_apply,map_mul]
  have hm (z : B ⊗[R] B) : j (mul' R B z) = mul' D A (q z) := by
    induction z using TensorProduct.inductionOn with
    | add b c hb hc => simp only [map_add,hb,hc]
    | tmul b c => rw [h,mul'_apply,mul'_apply,map_mul]
  obtain ⟨⟨z,u⟩,hz⟩ := IsLocalizedModule.surj S q (σ.sec 1)
  change (u:R) • σ.sec 1 = q z at hz
  have hc : q.comp (leftOuter z) = q.comp (rightOuter z) := by
    apply LinearMap.ext
    intro x
    have he := (σ.left (j x) 1).symm.trans ((congrArg σ.sec ((mul_one _).trans (one_mul _).symm)).trans (σ.right 1 (j x)))
    rw [comp_apply,comp_apply,hl,hr,← hz,outerLeft,outerRight,
      ← IsScalarTower.algebraMap_smul D (u:R),map_smul,map_smul]
    exact congrArg ((algebraMap R D u) • ·) he
  obtain ⟨v,hv⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S q _ _ hc
  have hp : j.toLinearMap (mul' R B z) = j.toLinearMap ((u:R) • (1:B)) := by
    change j (mul' R B z) = j ((u:R) • (1:B))
    rw [hm,← hz,map_smul j,map_one j,← IsScalarTower.algebraMap_smul D (u:R),
      map_smul,σ.splits,IsScalarTower.algebraMap_smul]
  obtain ⟨w,hw⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := j.toLinearMap) hp
  refine ⟨w*(v*u),(w:R) • (v:R) • z,?_,?_⟩
  · apply LinearMap.ext
    intro x
    have h' : (v:R) • leftOuter z x = (v:R) • rightOuter z x := LinearMap.congr_fun hv x
    rw [outerLeft,outerRight] at h' ⊢
    rw [map_smul,map_smul,map_smul,map_smul,h']
  · change (w:R) • mul' R B z = (w:R) • (u:R) • (1:B) at hw
    rw [map_smul,map_smul,smul_comm (w:R) (v:R),hw,Submonoid.coe_mul,Submonoid.coe_mul,
      mul_smul,mul_smul,smul_comm (v:R) (w:R)]

omit [Module.Finite R B] in
theorem outerProduct (z : B ⊗[R] B) (x : B) :
    mul' R B (leftOuter z x) = x * mul' R B z := by
  rw [outerLeft]
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,mul_add]
  | tmul u v => rw [rTensor_tmul,mulLeft_apply,mul'_apply,mul'_apply,mul_assoc]

omit [Module.Finite R B] in
theorem outerBilinear (z : B ⊗[R] B) (hc : leftOuter z = rightOuter z) (a b x : B) :
    leftOuter z (a * (x*b)) = (mulLeft R a).rTensor B ((mulRight R b).lTensor B (leftOuter z x)) := by
  have hl (y : B) : leftOuter z (a*y) = (mulLeft R a).rTensor B (leftOuter z y) := by
    rw [outerLeft,outerLeft]
    clear hc
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
    | tmul u v => simp only [rTensor_tmul,mulLeft_apply,mul_assoc]
  rw [hl,hc,outerRight,outerRight]
  clear hl hc
  congr 1
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | tmul u v => simp only [lTensor_tmul,mulRight_apply,mul_assoc]

end LeanK6.ColoredSpheres.Bar

namespace LeanK6.ColoredSpheres.Bar
universe v
variable (k : Type*) {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

theorem partialSection (z : B ⊗[R] B) (a : R) (hc : leftOuter z = rightOuter z)
    (hp : mul' R B z = a • (1:B)) :
    ∃ g : Word k B 0 →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B 0,
      (insertion k R B 0).comp g = den k B _ a := by
  let l : Word k B 0 →+ RelWord k R B 0 := (leftOuter z).toAddMonoidHom
  let g : Word k B 0 →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B 0 :=
    { toFun := l
      map_add' := fun x y => map_add (leftOuter z) x y
      map_smul' := by
        intro t x
        change l (t • x) = t • l x
        induction t using TensorProduct.induction_on with
        | zero =>
          exact (congrArg l (zero_smul (B ⊗[k] Bᵐᵒᵖ) x)).trans
            ((map_zero l).trans (zero_smul (B ⊗[k] Bᵐᵒᵖ) (l x)).symm)
        | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
        | tmul u v =>
          exact (congrArg l ((term k B 0).act u v x)).trans
            ((outerBilinear z hc u v.unop x).trans ((rel k R B 0).act u v _).symm) }
  refine ⟨g,LinearMap.ext fun x => ?_⟩
  refine (outerProduct z x).trans (Eq.trans ?_ (den_word k B a x).symm)
  let y : B := x
  change y * mul' R B z = a • y
  rw [hp,mul_smul_comm,mul_one]

variable {D A : Type*} [CommRing D] [Algebra R D] [Ring A] [Algebra R A]
  [Algebra D A] [IsScalarTower R D A]
  [IsNoetherianRing R] [Module.Finite R B]

/-- No localization theorem for Hochschild homology is required:
dual coordinates and the separability section are cleared first. -/
theorem localizedInsertion (S : Submonoid R) [IsLocalization S D] (j : B →ₐ[R] A)
    [IsLocalizedModule S j.toLinearMap] {ι : Type*} [Fintype ι]
    (e : Basis ι D A) (σ : SplitMul D A) (n : ℕ) :
    Function.Surjective (LocalizedModule.map S (centralMap k R B n)) := by
  obtain ⟨t,w,f,ht⟩ := frameOfBasis S j.toLinearMap e
  obtain ⟨a,z,hc,hp⟩ := clearSplit S j σ
  exact ontoWithDen k B S t a (scaledExact k w f _ ht) (partialSection k z _ hc hp) n

end LeanK6.ColoredSpheres.Bar

