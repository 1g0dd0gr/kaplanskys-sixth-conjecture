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

public import LeanK6.ColoredSpheres.Meridians.CentralMeridian

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The Drinfeld map converts convolution by a class function into central multiplication -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.RegularTrace LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)

abbrev incline (K J : Type*) [Field K] [Ring J] [HopfAlgebra K J] :
    J ⊗[K] J →ₐ[K] (J ⊗[K] J) ⊗[K] J :=
  Algebra.TensorProduct.map (Bialgebra.comulAlgHom K J) (AlgHom.id K J)
abbrev outer (K J : Type*) [Field K] [Ring J] [HopfAlgebra K J] :
    J ⊗[K] J →ₐ[K] (J ⊗[K] J) ⊗[K] J :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id K J)
abbrev inner (K J : Type*) [Field K] [Ring J] [HopfAlgebra K J] :
    J ⊗[K] J →ₐ[K] (J ⊗[K] J) ⊗[K] J :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id K J)

theorem incline_raw : incline K J T.raw = outer K J T.raw * inner K J T.raw := by
  simp only [Crossing.raw,incline,outer,inner,map_sum,Algebra.TensorProduct.map_tmul,
    Bialgebra.comulAlgHom_apply,AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply]
  rw [T.hex_l,Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

theorem incline_flip : incline K J T.flip = inner K J T.flip * outer K J T.flip := by
  have h := congrArg (TensorProduct.comm K J (J ⊗[K] J)) T.hex_r
  simp only [map_sum,TensorProduct.comm_tmul] at h
  simp only [Crossing.flip,incline,outer,inner,map_sum,Algebra.TensorProduct.map_tmul,
    Bialgebra.comulAlgHom_apply,AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply]
  rw [h,Finset.sum_mul]
  simp only [Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

theorem incline_mono : incline K J T.monodromy =
    inner K J T.flip * outer K J T.monodromy * inner K J T.raw := by
  rw [Crossing.monodromy,map_mul,incline_flip,incline_raw,map_mul]
  simp only [mul_assoc]

theorem monodromy_partial (f : Dual K J) :
    partialL f T.monodromy = T.drinfeld f := by
  rw [T.monodromy_sum]
  simp only [map_sum,partialL_apply,T.drinfeld_apply]

def partialPair (f g : Dual K J) : (J ⊗[K] J) ⊗[K] J →ₗ[K] J :=
  (TensorProduct.lid K J).toLinearMap.comp (((LinearMap.mul' K K).comp (TensorProduct.map f g)).rTensor J)

theorem partialPair_apply (f g : Dual K J) (a : J ⊗[K] J) (b : J) :
    partialPair f g (a ⊗ₜ[K] b) = ((LinearMap.mul' K K).comp (TensorProduct.map f g)) a • b := rfl

theorem trace_outer (f g : Dual K J) (a b c d : J) (z : J ⊗[K] J) :
    partialPair f g
      (inner K J (a ⊗ₜ[K] b) * outer K J z * inner K J (c ⊗ₜ[K] d)) =
    g (a*c) • (b * partialL f z * d) := by
  induction z using TensorProduct.inductionOn with
  | add X Y hx hy => rw [map_add,mul_add,add_mul,map_add,hx,hy,map_add,mul_add,add_mul,smul_add]
  | tmul x y =>
    simp only [inner,outer,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,partialL_apply,partialPair_apply,
      LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
      mul_smul_comm,smul_mul_assoc,smul_smul,mul_comm (f x)]

theorem trace_incline (f g : Dual K J) (z : J ⊗[K] J) :
    partialPair f g (incline K J z) =
      partialL (conv f g) z := by
  induction z using TensorProduct.inductionOn with
  | add X Y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x y => rfl

theorem drinfeld_conv (hs : Function.Involutive S) (f g : Dual K J)
    (hf : ∀ a b, f (a*b) = f (b*a)) :
    T.drinfeld (conv f g) = T.drinfeld f * T.drinfeld g := by
  rw [← monodromy_partial,← trace_incline,incline_mono]
  conv_lhs =>
    arg 2
    rw [Crossing.flip,Crossing.raw,map_sum,map_sum,Finset.sum_mul,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [map_sum,trace_outer,monodromy_partial]
  rw [T.drinfeld_apply g]
  simp only [Finset.mul_sum,mul_smul_comm,← mul_assoc,central T hs f hf]

end LeanK6.IntegralTensors.RegularMeridian
