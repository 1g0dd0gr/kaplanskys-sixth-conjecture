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
public import LeanK6.InvariantTensors.StructureConstants.MarkedGenericFibrePoints

/-!
The entries of the universal gauge and its inverse generate the group coordinate ring
on the generic fibre.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit Split MvPolynomial
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (F : Rules S)

theorem backwardDet_inverse :
    algebraMap (Polys F.n k) (Coord F.n k) (denominator F.n k) *
      (∏ l, ((universal F.n k l)⁻¹).det) = 1 := by
  have h : algebraMap (Polys F.n k) (Coord F.n k) (denominator F.n k) =
      ∏ l, (universal F.n k l).det := by
    simp only [denominator,map_prod,RingHom.map_det,universal]
  rw [h,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => by
    rw [← Matrix.det_mul,Matrix.mul_nonsing_inv _ (det_unit F.n k l),Matrix.det_one]

theorem actual_gauge_generators :
    Algebra.adjoin k (Set.range (entries F.n k)) = ⊤ := by
  classical
  let G := Coord F.n k
  let A := Algebra.adjoin k (Set.range (entries F.n k))
  have gen (j : GaugeIndex F.n) : entries F.n k j ∈ A := Algebra.subset_adjoin ⟨j,rfl⟩
  let m := algebraMap (Polys F.n k) G
  have poly_mem (P : Polys F.n k) : m P ∈ A := by
    induction P using MvPolynomial.induction_on with
    | C c => exact A.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      exact A.mul_mem hp (gen ⟨j.1,true,j.2⟩)
  let back : G := ∏ l, ((universal F.n k l)⁻¹).det
  have bm : back ∈ A := by
    apply A.prod_mem
    intro l _
    let M : Matrix (Fin (F.n l)) (Fin (F.n l)) A :=
      fun i j => ⟨(universal F.n k l)⁻¹ i j,gen ⟨l,false,i,j⟩⟩
    have hm : A.val.toRingHom.mapMatrix M = (universal F.n k l)⁻¹ := by ext; rfl
    have h : (M.det : G) = ((universal F.n k l)⁻¹).det :=
      (A.val.toRingHom.map_det M).trans (congrArg Matrix.det hm)
    exact h ▸ M.det.property
  apply top_unique
  intro z _
  obtain ⟨n,P,hP⟩ := IsLocalization.Away.surj (denominator F.n k) z
  have h : z = m P * back^n := by
    calc
      z = z * (m (denominator F.n k) * back)^n := by rw [backwardDet_inverse F,one_pow,mul_one]
      _ = (z * m (denominator F.n k)^n) * back^n := by rw [mul_pow,mul_assoc]
      _ = _ := by rw [hP]
  exact h ▸ A.mul_mem (poly_mem P) (A.pow_mem bm n)

end LeanK6.Structure.Shape
