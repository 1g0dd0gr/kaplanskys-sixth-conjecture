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

public import LeanK6.Moduli.Stacks.EtaleCharts.TangentRankLinear
public import LeanK6.Moduli.Stacks.EtaleCharts.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff
open MvPolynomial

variable {X Y : Affine} {n : ℕ} {x : X.C}

namespace TangentDim

def coordinate (x : X.C) (i : X.I) : X.tangentSpace x →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp (X.tangentSpace x).subtype

def differential (x : X.C) (j : X.J) : (X.I → ℂ) →ₗ[ℂ] ℂ :=
  (fderiv ℂ (PolynomialData.value (X.eqn j)) x.val).toLinearMap

theorem differential_apply (x : X.C) (j : X.J) (v : X.I → ℂ) :
    differential x j v = PolynomialData.jac (X.eqn j) x.val v :=
  PolynomialData.derivative _ _ _

theorem differential_single [DecidableEq X.I] (x : X.C) (j : X.J) (i : X.I) :
    differential x j (Pi.single i 1) = aeval x.val (pderiv i (X.eqn j)) := by
  rw [differential_apply,PolynomialData.jac,Finset.sum_eq_single i]
  · simp
  · intro k _ h
    rw [Pi.single_eq_of_ne h,mul_zero]
  · simp

theorem projection (h : TangentDim X x n) :
    ∃ index : Fin n → X.I, Function.Bijective (LinearMap.pi (coordinate x ∘ index)) :=
  coordinates (coordinate x) (fun _ _ e => Subtype.ext (funext e)) h

theorem rows (h : TangentDim X x n) : Nonempty (IndependentRows X x n) := by
  classical
  obtain ⟨K,_,row,c,ind,span⟩ := select (differential x)
  obtain ⟨index,coord⟩ := h.projection
  let J := LinearMap.pi (differential x ∘ row)
  have kernel (v : X.I → ℂ) : v ∈ X.tangent x ↔ J v = 0 := by
    constructor
    · intro hv
      exact funext fun k => (differential_apply x (row k) v).trans (hv (row k))
    · intro hv j
      rw [← differential_apply,span j,LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [LinearMap.smul_apply,show differential x (row k) v = 0 from congrFun hv k,smul_zero]
  have values (v : X.I → ℂ) : J v =
      fun k => PolynomialData.jac (X.eqn (row k)) x.val v :=
    funext fun k => differential_apply x (row k) v
  refine ⟨⟨K,row,index,?_,c,?_⟩⟩
  · simp only [← values]
    constructor
    · intro u v huv
      have e : J u = J v := congrArg Prod.snd huv
      have a : u - v ∈ X.tangent x := (kernel _).mpr (by rw [map_sub,e,sub_self])
      have t : (⟨u-v,a⟩ : X.tangentSpace x) = 0 := by
        apply coord.injective
        rw [map_zero]
        have l : u ∘ index = v ∘ index := congrArg Prod.fst huv
        exact funext fun i => sub_eq_zero.mpr (congrFun l i)
      exact sub_eq_zero.mp (congrArg Subtype.val t)
    · rintro ⟨y,z⟩
      obtain ⟨u,hu⟩ := surjective ind z
      obtain ⟨v,hv⟩ := coord.surjective (y - u ∘ index)
      refine ⟨v.val + u,Prod.ext ?_ ?_⟩
      · change v.val ∘ index + u ∘ index = y
        exact (congrArg (· + u ∘ index) hv).trans (sub_add_cancel y _)
      · change J (v.val+u) = z
        rw [map_add,(kernel v.val).mp v.property,zero_add]
        exact hu
  · intro j i
    have e := LinearMap.congr_fun (span j) (Pi.single i 1)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,differential_single,smul_eq_mul] at e
    exact e

end TangentDim

theorem Smooth.tangentDim (h : Smooth X n) (x : X.C) : TangentDim X x n := by
  let d := (h x).some
  let p := LinearMap.pi (TangentDim.coordinate x ∘ d.index)
  have b : Function.Bijective p := by
    constructor
    · intro u v e
      exact Subtype.ext (d.projection.injOn u.property v.property e)
    · intro v
      obtain ⟨u,hu,e⟩ := d.projection.surjOn (mem_univ v)
      exact ⟨⟨u,hu⟩,e⟩
  unfold TangentDim
  rw [(LinearEquiv.ofBijective p b).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem Etale.tangentDim {f : Regular X Y} (hf : Etale f) (x : X.C)
    (hy : TangentDim Y (f.map x) n) : TangentDim X x n := by
  let d := (fderiv ℂ f.ambient x.val).toLinearMap
  let p := (d.comp (X.tangentSpace x).subtype).codRestrict (Y.tangentSpace (f.map x))
    (fun v => (hf.tangent x).mapsTo v.property)
  have b : Function.Bijective p := (hf.tangent x).bijective
  exact (LinearEquiv.ofBijective p b).finrank_eq.trans hy

end LeanK6.Divisibility.Algebraic
end
