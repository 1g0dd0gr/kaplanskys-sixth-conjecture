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

public import LeanK6.Algebra.Double.Legs
public import LeanK6.Algebra.Double.AntiProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The Hopf axioms and involution from two families of generators. -/
noncomputable section
namespace LeanK6.Power.Half.Double.Leg
open Module LeanK6.GroundField
open scoped TensorProduct

variable {K ι B : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Ring B] [Algebra K B]
  {p q : ι → B} (G : Generates K p q)
variable {L N : Leg ι K}
  {D : B →ₐ[K] B ⊗[K] B} {E : B →ₐ[K] K} {S : B →ₗ[K] B}
  (M : Model L D E S p) (U : Model N D E S q)
  (hL : L.Laws) (hN : N.Laws)
  (hm : ∀ a b : B, S (a*b) = S b * S a) (ho : S 1 = 1)
include G M U hL hN

theorem coass :
    TensorProduct.assoc K B B B ∘ₗ D.toLinearMap.rTensor B ∘ₗ D.toLinearMap =
      D.toLinearMap.lTensor B ∘ₗ D.toLinearMap := by
  let p := (Algebra.TensorProduct.assoc K K K B B B).toAlgHom.comp
    ((Algebra.TensorProduct.map D (AlgHom.id K B)).comp D)
  let q := (Algebra.TensorProduct.map (AlgHom.id K B) D).comp D
  have h : p = q := G.ext (M.coass hL) (U.coass hN)
  exact congrArg AlgHom.toLinearMap h

theorem counitL :
    E.toLinearMap.rTensor B ∘ₗ D.toLinearMap = TensorProduct.mk K _ _ 1 := by
  let p := (Algebra.TensorProduct.map E (AlgHom.id K B)).comp D
  let q : B →ₐ[K] K ⊗[K] B := Algebra.TensorProduct.includeRight
  have h : p = q := G.ext (M.leftCounit hL) (U.leftCounit hN)
  exact congrArg AlgHom.toLinearMap h

theorem counitR :
    E.toLinearMap.lTensor B ∘ₗ D.toLinearMap = (TensorProduct.mk K _ _).flip 1 := by
  let p := (Algebra.TensorProduct.map (AlgHom.id K B) E).comp D
  let q : B →ₐ[K] B ⊗[K] K := Algebra.TensorProduct.includeLeft
  have h : p = q := G.ext (M.rightCounit hL) (U.rightCounit hN)
  exact congrArg AlgHom.toLinearMap h

include hm ho in
theorem laws : operatorLaws D.toLinearMap E.toLinearMap S := by
  refine ⟨map_one D,?_,map_one E,?_,coass G M U hL hN,counitL G M U hL hN,counitR G M U hL hN,?_,?_⟩
  · apply LinearMap.ext
    intro a; apply LinearMap.ext; intro b
    exact map_mul D a b
  · apply LinearMap.ext
    intro a; apply LinearMap.ext; intro b
    exact map_mul E a b
  · exact LinearMap.ext (lift_left G D E S hm ho (M.leftAntipode hL) (U.leftAntipode hN))
  · exact LinearMap.ext (lift_right G D E S hm ho (M.rightAntipode hL) (U.rightAntipode hN))

include hm ho in
theorem involutive : Function.Involutive S :=
  lift_invol G S hm ho (M.invol hL) (U.invol hN)

end LeanK6.Power.Half.Double.Leg
