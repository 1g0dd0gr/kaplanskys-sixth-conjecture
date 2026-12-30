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

public import LeanK6.TensorNorms.Filtrations.Read

@[expose] public section

/-!
# Untwisting the Yetter–Drinfeld relation

First prove a convolution cancellation on H-valued rows with arbitrary
vector-space coefficients. This works without an inverse antipode.
Then use *the same Hopf basis* to rewrite every coefficient operator
times an action operator into ordered (action, coefficient) monomials.
-/
noncomputable section
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField LeanK6.RegularTrace
open scoped TensorProduct

variable {K H ι : Type*} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι]
  (b : Basis ι K H)
  {M : Type*} [AddCommGroup M] [Module K M]

/-- Right multiplication on the H index of an H-valued row. -/
def right : (ι → M) →ₗ[K] H →ₗ[K] (ι → M) where
  toFun f :=
    { toFun := fun h r => ∑ q, b.coord r (b q * h) • f q
      map_add' h k := by funext r; simp only [mul_add,map_add,add_smul,Pi.add_apply,
        Finset.sum_add_distrib]
      map_smul' a h := by funext r; simp only [mul_smul_comm,map_smul,smul_eq_mul,
        RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,smul_smul] }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    funext r
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      smul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    apply LinearMap.ext
    intro h
    funext r
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply,Finset.smul_sum,smul_smul,mul_comm a]

theorem right_app (f : ι → M) (h : H) (r : ι) :
    right b f h r = ∑ q, b.coord r (b q * h) • f q := rfl

theorem right_one (f : ι → M) : right b f 1 = f := by
  classical
  funext r
  simp [right_app,Basis.coord_apply]

theorem right_mul (f : ι → M) (h g : H) :
    right b (right b f h) g = right b f (h*g) := by
  funext r
  simp only [right_app, Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul,← mul_assoc]
  have e : b q * h = ∑ j, b.coord j (b q*h) • b j := (b.sum_repr _).symm
  conv_rhs => rw [e]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def twist (F : H →ₗ[K] (ι → M)) (S : H →ₗ[K] H) : H →ₗ[K] (ι → M) :=
  (TensorProduct.lift ((right b).comp F)).comp
    ((S.lTensor H).comp Coalgebra.comul)

theorem twist_repr (F : H →ₗ[K] (ι → M)) (S : H →ₗ[K] H) {h : H}
    {α : Type*} (r : Coalgebra.Repr K h α) :
    twist b F S h = ∑ i ∈ r.index, right b (F (r.left i)) (S (r.right i)) := by
  simp only [twist,LinearMap.comp_apply,← r.eq,map_sum,LinearMap.lTensor_tmul,
    TensorProduct.lift.tmul]

theorem untwist (F : H →ₗ[K] (ι → M)) (h : H) :
    twist b (twist b F LinearMap.id) (HopfAlgebra.antipode K) h = F h := by
  let r := Coalgebra.Repr.arbitrary K h
  have e := congrArg (TensorProduct.lift ((right b).comp F)) (tensor_cancel r)
  simp only [map_sum,TensorProduct.lift.tmul,LinearMap.comp_apply,right_one] at e
  rw [twist_repr _ _ _ r]
  simp_rw [fun i => twist_repr b F LinearMap.id (Coalgebra.Repr.arbitrary K (r.left i))]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.id_apply, right_mul]
  exact e

theorem twist_coord (F : H →ₗ[K] (ι → M)) (S : H →ₗ[K] H) (h r : ι) :
    twist b F S (b h) r =
      ∑ a, ∑ j, ∑ q, (comul (read b) h a j * b.coord r (b q * S (b j))) • F (b a) q := by
  rw [twist_repr _ _ _ (expansion b (b h))]
  simp only [expansion,Fintype.sum_prod_type,Finset.sum_apply,map_smul,LinearMap.smul_apply,
    Pi.smul_apply,right_app,Finset.smul_sum,smul_smul]
  rfl

abbrev Step (ι : Type*) := ι × ι × ι × ι × ι × ι

def factor (t : Table ι) (h r : ι) (s : Step ι) : K :=
  let (a,j,q,u,v,g) := s
  (comul (read b) h a j * b.coord r (b q * HopfAlgebra.antipode K (b j))) *
    (comul (read b) a u v * (t.mulCoeff u g q : K))

def outA (s : Step ι) := s.2.2.2.2.1
def outC (s : Step ι) := s.2.2.2.2.2

end LeanK6.Power.Half.Double
