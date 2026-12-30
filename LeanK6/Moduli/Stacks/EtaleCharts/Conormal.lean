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

public import LeanK6.Moduli.Stacks.EtaleCharts.AlgebraicSmooth
public import Mathlib.RingTheory.Nakayama

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Conormal
open MvPolynomial

variable {X : Affine} (x : X.C)

abbrev maximal : Ideal (MvPolynomial X.I ℂ) := RingHom.ker (aeval x.val).toRingHom

abbrev product := maximal x * X.relations

abbrev image : Ideal (MvPolynomial X.I ℂ ⧸ product x) :=
  Ideal.map (Ideal.Quotient.mk (product x)) X.relations

theorem vanishing : X.relations ≤ maximal x := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact x.property j

theorem product_zero :
    Ideal.map (Ideal.Quotient.mk (product x)) (maximal x) * image x = ⊥ := by
  rw [image,← Ideal.map_mul]
  exact Ideal.map_quotient_self (product x)

theorem square : image x ^ 2 = ⊥ := by
  rw [pow_two]
  apply bot_unique
  rw [← product_zero x]
  gcongr
  exact Ideal.map_mono (vanishing x)

abbrev coordinates : X.I → MvPolynomial X.I ℂ ⧸ product x :=
  fun i => Ideal.Quotient.mk (product x) (MvPolynomial.X i)

theorem eval_coordinates (p : MvPolynomial X.I ℂ) :
    aeval (coordinates x) p = Ideal.Quotient.mk (product x) p := by
  have h : aeval (coordinates x) = Ideal.Quotient.mkₐ ℂ (product x) :=
    MvPolynomial.algHom_ext fun i => aeval_X (coordinates x) i
  exact DFunLike.congr_fun h p

theorem exists_section (h : Algebra.FormallySmooth ℂ X.Coord) :
    ∃ y : X.Pt (MvPolynomial X.I ℂ ⧸ product x), ∀ i, coordinates x i - y.val i ∈ image x := by
  let q := Ideal.Quotient.mkₐ ℂ (product x)
  let r := Ideal.Quotient.mkₐ ℂ (image x)
  let u : X.Coord →ₐ[ℂ] _ := Ideal.Quotient.liftₐ X.relations (r.comp q)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  obtain ⟨s,hs⟩ := Algebra.FormallySmooth.exists_lift (image x) ⟨2,square x⟩ u
  refine ⟨Affine.push s X.universal,fun i => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,sub_eq_zero]
  exact (DFunLike.congr_fun hs (X.universal.val i)).symm

theorem zero_of_zero_derivative (h : Algebra.FormallySmooth ℂ X.Coord)
    {p : MvPolynomial X.I ℂ} (hp : p ∈ X.relations)
    (hd : ∀ i, aeval x.val (pderiv i p) = 0) : p ∈ product x := by
  obtain ⟨y,hy⟩ := exists_section x h
  have e : aeval y.val p = 0 := by
    have k : X.relations ≤ RingHom.ker (aeval y.val).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact y.property j
    exact k hp
  have d : AlgebraicSmooth.jac (coordinates x) p (coordinates x - y.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have a : pderiv i p ∈ maximal x := hd i
    have b := Ideal.mul_mem_mul
      (Ideal.mem_map_of_mem (Ideal.Quotient.mk (product x)) a) (hy i)
    rw [product_zero,Ideal.mem_bot] at b
    rw [eval_coordinates]
    exact b
  have w := AlgebraicSmooth.taylor (square x) (coordinates x)
    (v := coordinates x - y.val) hy p
  rw [sub_sub_cancel,e,d,sub_zero,eval_coordinates] at w
  exact Ideal.Quotient.eq_zero_iff_mem.mp w.symm

end LeanK6.Divisibility.Algebraic.Conormal
end
