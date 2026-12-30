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

public import LeanK6.TensorNorms.Filtrations.Action
public import LeanK6.Algebra.Antipode.AntipodeCoproduct

@[expose] public section

/-! # Hopf tables in a fixed basis -/
noncomputable section

namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField Module
open scoped Kronecker

variable {K : Type*} [Field K] {ι J : Type*} [Fintype ι] [Fintype J]
  {t : Table ι} {x : Slot ι → K} {T : Table J}
  {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def Action.eval (R : Action T K V) : (J → K) →ₗ[K] Matrix V V K where
  toFun a := ∑ j, a j • R.mat j
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,smul_smul]

def prodCoeff (T : Table J) (a b : J → K) : J → K :=
  fun k => ∑ i, ∑ j, a i * (b j * (T.mulCoeff i j k : K))

theorem Action.eval_mul (R : Action T K V) (a b : J → K) :
    R.eval a * R.eval b = R.eval (prodCoeff T a b) := by
  simp only [eval,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_mul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.mul_smul,R.mul,Finset.smul_sum,smul_smul]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,prodCoeff]

theorem Action.eval_unit (R : Action T K V) : R.eval (fun a => (T.unitCoeff a : K)) = 1 :=
  R.unit

end LeanK6.Power.Half

namespace LeanK6.Power.Half
open Module LeanK6.GroundField LeanK6.RegularTrace
open scoped TensorProduct

variable {K H ι : Type*} [Field K] [Ring H] [Fintype ι] {t : Table ι}

section Actual
variable [HopfAlgebra K H] (b : Basis ι K H)

/-- Read the three structural maps in the chosen basis. -/
def read : Slot ι → K :=
  coordinates b Coalgebra.comul Coalgebra.counit (HopfAlgebra.antipode K)

def expansion (h : H) : Coalgebra.Repr K h (ι × ι) where
  index := Finset.univ
  left p := (b.tensorProduct b).coord p (Coalgebra.comul h) • b p.1
  right p := b p.2
  eq := by
    simpa only [Fintype.sum_prod_type,TensorProduct.smul_tmul',Basis.tensorProduct_apply,Basis.coord_apply] using
      (b.tensorProduct b).sum_repr (Coalgebra.comul h)

theorem read_valid [DecidableEq ι] (hb : Fits b t) : Valid t (read b) := by
  apply (laws_iff_valid b t _ _ _ hb).mp
  exact ⟨Bialgebra.comul_one, Bialgebra.mul_compr₂_comul, Bialgebra.counit_one,
    Bialgebra.mul_compr₂_counit, Coalgebra.coassoc, Coalgebra.rTensor_counit_comp_comul,
    Coalgebra.lTensor_counit_comp_comul, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul⟩

theorem read_reverse_of_sum (hb : Fits b t) (S : H → H)
    (h : ∀ k, let r := expansion b (b k)
      ∑ i ∈ r.index, S (r.right i) * r.left i = Coalgebra.counit (R := K) (b k) • (1:H)) :
    ReverseLaw t (read b) (fun g w => b.coord w (S (b g))) := by
  have mul (a i : ι) (x : H) :
      b.coord a (x * b i) = ∑ w, b.coord w x * (t.mulCoeff w i a : K) := by
    have e : x = ∑ j, b.coord j x • b j := (b.sum_repr x).symm
    conv_lhs => rw [e]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,hb.2]
  intro k a
  have e := congrArg (b.coord a) (h k)
  simp only [expansion,Fintype.sum_prod_type,mul_smul_comm,map_sum,map_smul,
    smul_eq_mul,mul,hb.1,Finset.mul_sum] at e
  rw [Finset.sum_comm] at e
  exact e

theorem read_reverse (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) :
    ReverseLaw t (read b) (antipode (read b)) :=
  read_reverse_of_sum b hb (HopfAlgebra.antipode K)
    (fun k => by
      have e := congrArg (HopfAlgebra.antipode K)
        (HopfAlgebra.sum_antipode_mul_eq_smul (expansion b (b k)))
      simpa only [map_sum, antipode_product K, hs _, map_smul, HopfAlgebra.antipode_one]
        using e)

theorem read_reverse_bijective (hb : Fits b t)
    (hs : Function.Bijective (HopfAlgebra.antipode K (A := H))) :
    ReverseLaw t (read b) (fun g w => b.coord w
      (Function.invFun (HopfAlgebra.antipode K) (b g))) := by
  apply read_reverse_of_sum b hb
  intro k
  apply hs.1
  simp only [map_sum,antipode_product K,Function.rightInverse_invFun hs.2 _,
    map_smul,HopfAlgebra.antipode_one]
  exact HopfAlgebra.sum_antipode_mul_eq_smul (expansion b (b k))

end Actual

end LeanK6.Power.Half
