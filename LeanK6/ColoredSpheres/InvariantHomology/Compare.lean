/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Comparison of projective resolutions over a possibly noncommutative
ring by inverse lifts and homotopies.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Class

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 85000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside.Resolution
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

set_option warn.classDefReducibility false
attribute [local instance low] tensModule

variable {T : Type*} [Ring T]
  {P Q : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module T (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module T (Q n)]
  (d : ∀ n, P (n+1) →ₗ[T] P n) (b : ∀ n, Q (n+1) →ₗ[T] Q n)
  (f : ∀ n, P n →ₗ[T] Q n)
  (comm : ∀ n, (b n).comp (f (n+1)) = (f n).comp (d n))
  (onto : Function.Surjective (d 0))
  (ep : ∀ n, range (d (n+1)) = ker (d n))
  (eq : ∀ n, range (b (n+1)) = ker (b n))
  [∀ n : ℕ, Projective T (Q (n+1))]

section Inverse
variable [∀ n : ℕ, Projective T (P (n+1))] (bij : Function.Bijective (f 0))

include comm onto ep eq bij in
/-- A piece of the inverse comparison G and a homotopy from GF to 1.
The adjacent lift in degree n+1 is retained to act on boundaries. -/
theorem inverse_piece (n : ℕ) :
    ∃ (g : Q (n+1) →ₗ[T] P (n+1)) (s : P n →ₗ[T] P (n+1))
      (u : Q (n+2) →ₗ[T] P (n+2)) (v : P (n+1) →ₗ[T] P (n+2)),
      (d (n+1)).comp u = g.comp (b (n+1)) ∧
      (d (n+1)).comp v = LinearMap.id - g.comp (f (n+1)) - s.comp (d n) := by
  have step (n : ℕ) (h : Q n →ₗ[T] P n) (s : P n →ₗ[T] P (n+1))
      (g : Q (n+1) →ₗ[T] P (n+1)) (hg : (d n).comp g = h.comp (b n))
      (hs : ∀ x, d n (s (d n x)) = d n x - h (f n (d n x))) :
      ∃ (u : Q (n+2) →ₗ[T] P (n+2)) (v : P (n+1) →ₗ[T] P (n+2)),
        (d (n+1)).comp u = g.comp (b (n+1)) ∧
        (d (n+1)).comp v = LinearMap.id - g.comp (f (n+1)) - s.comp (d n) := by
    obtain ⟨u,hu⟩ := lift_range (d (n+1)) (g.comp (b (n+1))) (by
      intro x
      rw [ep,mem_ker,comp_apply,← comp_apply,hg,comp_apply]
      have hx : b n (b (n+1) x) = 0 := by
        rw [← mem_ker,← eq]
        exact mem_range_self _ _
      rw [hx,map_zero])
    obtain ⟨v,hv⟩ := lift_range (d (n+1)) (LinearMap.id - g.comp (f (n+1)) - s.comp (d n)) (by
      intro x
      rw [ep,mem_ker]
      have he : d n (g (f (n+1) x)) = h (f n (d n x)) := by
        rw [← comp_apply,hg,comp_apply,← comp_apply (b n),comm,comp_apply]
      simp only [LinearMap.sub_apply,id_apply,comp_apply,map_sub,he,hs,sub_self])
    exact ⟨u,v,hu,hv⟩
  have hg : ∃ (h : Q n →ₗ[T] P n) (s : P n →ₗ[T] P (n+1))
      (g : Q (n+1) →ₗ[T] P (n+1)),
      (d n).comp g = h.comp (b n) ∧
      ∀ x, d n (s (d n x)) = d n x - h (f n (d n x)) := by
    induction n with
    | zero =>
      let e := LinearEquiv.ofBijective (f 0) bij
      let h := e.symm.toLinearMap
      obtain ⟨g,hg⟩ := lift_range (d 0) (h.comp (b 0)) fun x => onto _
      refine ⟨h,0,g,hg,?_⟩
      intro x
      rw [LinearMap.zero_apply,map_zero,show h (f 0 (d 0 x)) = d 0 x from e.symm_apply_apply _,
        sub_self]
    | succ n ih =>
      obtain ⟨h,s,g,hg,hs⟩ := ih
      obtain ⟨u,v,hu,hv⟩ := step n h s g hg hs
      refine ⟨g,v,u,hu,fun x => ?_⟩
      have hx : d n (d (n+1) x) = 0 := by
        rw [← mem_ker,← ep]
        exact mem_range_self _ _
      rw [← comp_apply,hv]
      simp only [LinearMap.sub_apply,id_apply,comp_apply,hx,map_zero,sub_zero]
  obtain ⟨h,s,g,hg,hs⟩ := hg
  exact ⟨g,s,step n h s g hg hs⟩

end Inverse

variable (k R U : Type*) [Field k] [CommRing R] [Algebra k T]
  [AddCommGroup U] [Module k U] [Module R U] [Module Tᵐᵒᵖ U]
  [SMulCommClass k R U] [SMulCommClass R Tᵐᵒᵖ U]
  [∀ n, Module k (P n)] [∀ n, Module k (Q n)]
  [∀ n, IsScalarTower k T (P n)] [∀ n, IsScalarTower k T (Q n)]

include comm in
omit [∀ n : ℕ, Projective T (Q (n+1))] in
theorem tensor_chain (n : ℕ) (x : Tens k T U (P (n+1))) :
    tensR k R U (b n) (tensR k R U (f (n+1)) x) =
    tensR k R U (f n) (tensR k R U (d n) x) := by
  change tens k U (b n) (tens k U (f (n+1)) x) = tens k U (f n) (tens k U (d n) x)
  rw [← comp_apply,← tens_comp,comm,tens_comp,comp_apply]

def onTor (n : ℕ) : homolog k R U d n →ₗ[R] homolog k R U b n :=
  Complex.onH (R:=R) (X:=fun i => Tens k T U (P i)) (Y:=fun i => Tens k T U (Q i))
    (fun i => tensR k R U (d i)) (fun i => tensR k R U (b i))
    (fun i => tensR k R U (f i)) (tensor_chain d b f comm k R U) n

include onto ep eq in
theorem surjective (sec : ∃ h : Q 0 →ₗ[T] P 0, (f 0).comp h = LinearMap.id) (n : ℕ) :
    Function.Surjective (onTor d b f comm k R U n) := by
  refine Complex.onH_onto (R:=R) (X:=fun i => Tens k T U (P i)) (Y:=fun i => Tens k T U (Q i))
    (fun i => tensR k R U (d i)) (fun i => tensR k R U (b i))
    (fun i => tensR k R U (f i)) (tensor_chain d b f comm k R U) n ?_
  intro y hy
  exact cycleLift k U d b f onto ep eq comm sec n hy

include onto ep eq in
theorem bijective [∀ n : ℕ, Projective T (P (n+1))] (bij : Function.Bijective (f 0)) (n : ℕ) :
    Function.Bijective (onTor d b f comm k R U n) := by
  let e := LinearEquiv.ofBijective (f 0) bij
  refine ⟨?_,surjective d b f comm onto ep eq k R U
    ⟨e.symm.toLinearMap,LinearMap.ext fun y => e.apply_symm_apply y⟩ n⟩
  refine Complex.onH_inj (R:=R) (X:=fun i => Tens k T U (P i)) (Y:=fun i => Tens k T U (Q i))
    (fun i => tensR k R U (d i)) (fun i => tensR k R U (b i))
    (fun i => tensR k R U (f i)) (tensor_chain d b f comm k R U) n ?_
  intro x hx hy
  obtain ⟨y,hy⟩ := hy
  change tens k U (b (n+1)) y = tens k U (f (n+1)) x at hy
  change tens k U (d n) x = 0 at hx
  obtain ⟨g,s,u,v,hu,hv⟩ := inverse_piece d b f comm onto ep eq bij n
  refine ⟨tens k U v x + tens k U u y,?_⟩
  change tens k U (d (n+1)) _ = x
  rw [map_add,← comp_apply,← tens_comp,hv,tens_sub,tens_sub,tens_id,tens_comp,tens_comp,
    ← comp_apply (tens k U (d (n+1))),← tens_comp k U (d (n+1)) u,hu,tens_comp]
  simp only [LinearMap.sub_apply,id_apply,comp_apply,hx,map_zero,sub_zero,hy,sub_add_cancel]

end Divisibility.InvariantHomology.Outside.Resolution
