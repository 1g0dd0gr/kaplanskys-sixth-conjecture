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

public import LeanK6.TensorNorms.Filtrations.Letter

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Two regular Hopf modules

The first leg has the left regular action, the second has right
multiplication through the antipode. Both use the regular left
coaction. Neither leg is required to be a Yetter–Drinfeld object.
-/
noncomputable section
namespace LeanK6.Power.Half.Double.Faithful
open Module LeanK6.GroundField CompatibleActionCoaction
open scoped TensorProduct Kronecker

universe v
variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Basis ι K H)
  {t : Table ι} (hb : Fits b t)

def action (hb : Fits b t) (ρ : H →ₐ[K] End K H) : Action t K ι where
  mat h := LinearMap.toMatrix b b (ρ (b h))
  unit := by
    have q : ∑ i, (t.unitCoeff i : K) • b i = 1 := by
      simp only [← hb.1]
      exact b.sum_repr _
    simp only [← map_smul,← map_sum,q,map_one,LinearMap.toMatrix_one]
  mul a c := by
    have q : b a * b c = ∑ i, (t.mulCoeff a c i : K) • b i := by
      simp only [← hb.2]
      exact (b.sum_repr _).symm
    simp only [← LinearMap.toMatrix_mul,← map_mul,q,map_sum,map_smul]

def rightAlg : H →ₐ[K] End K H := by
  let f : H →ₗ[K] End K H := (LinearMap.mul K H).flip.comp (HopfAlgebra.antipode K)
  apply AlgHom.ofLinearMap f
  · ext u
    change u * HopfAlgebra.antipode K (1 : H) = u
    rw [HopfAlgebra.antipode_one,mul_one]
  · intro a c
    ext u
    change u * HopfAlgebra.antipode K (a*c) =
      u * HopfAlgebra.antipode K c * HopfAlgebra.antipode K a
    rw [LeanK6.RegularTrace.antipode_product,mul_assoc]

def coaction (hb : Fits b t) : Coaction (read b) ι where
  mat g := Matrix.of fun i j => comul (read b) j g i
  counital := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Matrix.one_apply]
    conv_lhs => enter [2,g]; rw [mul_comm]
    simp only [(read_valid b hb).2.2.2.2.2.1,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,eq_comm]
  coassoc a c := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    conv_lhs => enter [2,g]; rw [mul_comm]
    conv_rhs => enter [2,g]; rw [mul_comm]
    exact ((read_valid b hb).2.2.2.2.1 j a c i).symm

def slice (i : ι) : H ⊗[K] H →ₗ[K] H :=
  (TensorProduct.rid K H).toLinearMap.comp ((b.coord i).lTensor H)

omit [Fintype ι] [DecidableEq ι] in
theorem slice_tmul (i : ι) (u v : H) : slice b i (u ⊗ₜ[K] v) = b.coord i v • u := by
  simp only [slice,LinearMap.comp_apply,LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul]

omit [DecidableEq ι] in
theorem delta (i : ι) :
    Coalgebra.comul (R := K) (b i) =
      ∑ g, ∑ j, comul (read b) i g j • (b g ⊗ₜ[K] b j) := by
  simpa only [expansion,Fintype.sum_prod_type,TensorProduct.smul_tmul'] using!
    (expansion b (b i)).eq.symm

omit [DecidableEq ι] in
theorem deltaS (i : ι) :
    Coalgebra.comul (R := K) (HopfAlgebra.antipode K (b i)) =
      ∑ g, ∑ j, comul (read b) i g j •
        (HopfAlgebra.antipode K (b j) ⊗ₜ[K] HopfAlgebra.antipode K (b g)) := by
  let T : H ⊗[K] H →ₗ[K] H ⊗[K] H :=
    (TensorProduct.map (HopfAlgebra.antipode K) (HopfAlgebra.antipode K)).comp
      (TensorProduct.comm K H H).toLinearMap
  have e := congrArg T ((Coalgebra.Repr.arbitrary K (b i)).eq.trans (delta b i))
  rw [LeanK6.RegularTrace.antipode_comul]
  simpa only [T,map_sum,map_smul,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul,TensorProduct.map_tmul] using e

theorem left_formula (ρ : H →ₐ[K] End K H) (i j h : ι) :
    left b (action b hb ρ) (coaction b hb) i j h =
      slice b i (Coalgebra.comul (ρ (b h) (b j))) := by
  have e : ρ (b h) (b j) = ∑ k, b.coord k (ρ (b h) (b j)) • b k :=
    (b.sum_repr _).symm
  conv_rhs => rw [e]
  simp only [map_sum,map_smul,delta,slice_tmul,Basis.coord_apply,Basis.repr_self_apply,
    ite_smul,one_smul,zero_smul,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [left,action,coaction,Matrix.mul_apply,Matrix.of_apply,LinearMap.toMatrix_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum,smul_smul,mul_comm]

theorem right_formula (ρ : H →ₐ[K] End K H) (i j h : ι) :
    CompatibleActionCoaction.right b (action b hb ρ) (coaction b hb) i j h =
      ∑ g, ∑ k, comul (read b) j g k • b.coord i (ρ (b h) (b k)) • b g := by
  simp only [CompatibleActionCoaction.right,action,coaction,Matrix.mul_apply,Matrix.of_apply,LinearMap.toMatrix_apply,
    Finset.sum_smul,smul_smul,Basis.coord_apply,mul_comm]

abbrev L (hb : Fits b t) := action b hb (Algebra.lmul K H)
abbrev D (hb : Fits b t) := action b hb rightAlg

theorem lhopf (i j : ι) :
    left b (L b hb) (coaction b hb) i j =
      conv (read b) b (CompatibleActionCoaction.right b (L b hb) (coaction b hb) i j) := by
  funext h
  unfold L
  rw [left_formula]
  change slice b i (Coalgebra.comul (b h * b j)) = _
  simp only [Bialgebra.comul_mul,delta,Finset.sum_mul,smul_mul_assoc]
  simp only [Finset.mul_sum,mul_smul_comm,Finset.smul_sum,map_sum,map_smul,
    Algebra.TensorProduct.tmul_mul_tmul,slice_tmul,conv,right_formula]
  rfl

theorem rhopf (i j : ι) :
    left b (D b hb) (coaction b hb) i j =
      conv (read b) (CompatibleActionCoaction.right b (D b hb) (coaction b hb) i j)
        (fun a => HopfAlgebra.antipode K (b a)) := by
  funext h
  unfold D
  rw [left_formula]
  change slice b i (Coalgebra.comul (b j * HopfAlgebra.antipode K (b h))) = _
  simp only [Bialgebra.comul_mul,delta,deltaS,Finset.mul_sum,mul_smul_comm]
  simp only [Finset.sum_mul,smul_mul_assoc,Finset.smul_sum,map_sum,map_smul,
    Algebra.TensorProduct.tmul_mul_tmul,slice_tmul,conv,right_formula]
  rfl

include hb in
theorem cancel (f : ι → H) :
    conv (read b) (conv (read b) f (fun a => HopfAlgebra.antipode K (b a))) b = f := by
  have he : conv (read b) (fun a => HopfAlgebra.antipode K (b a)) b =
      fun h => counit (read b) h • (1:H) := by
    funext h
    simpa only [conv,expansion,Fintype.sum_prod_type,map_smul,smul_mul_assoc] using!
      HopfAlgebra.sum_antipode_mul_eq_smul (expansion b (b h))
  rw [conv_assoc (read_valid b hb),he]
  funext i
  simp only [conv,mul_smul_comm,mul_one,smul_smul]
  simp [← Finset.sum_smul,(read_valid b hb).2.2.2.2.2.2.1,ite_smul]

theorem yd :
    CompatibleActionCoaction ((L b hb).tensor (read_valid b hb) (D b hb))
      ((coaction b hb).tensor (read_valid b hb) (coaction b hb)) := by
  rw [conv_iff b hb]
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [left_tensor b hb,right_tensor b hb,lhopf,rhopf,
      conv_assoc (read_valid b hb),cancel b hb,conv_assoc (read_valid b hb)]

def letter (hb : Fits b t) : Letter t (read b) where
  V := ι × ι
  R := (L b hb).tensor (read_valid b hb) (D b hb)
  A := (coaction b hb).tensor (read_valid b hb) (coaction b hb)
  compatible := yd b hb

end LeanK6.Power.Half.Double.Faithful
