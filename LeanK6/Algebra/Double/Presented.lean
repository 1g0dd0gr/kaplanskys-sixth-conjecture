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

public import LeanK6.Algebra.Double.Quotient

@[expose] public section

/-!
# Finite-dimensionality of the presented double

Untwisting in the universal algebra gives an ordered spanning system. Its left regular
module is therefore finite-dimensional, with compatible action and coaction.
-/
noncomputable section
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField

variable {K H ι : Type*} [Field K] [Fintype ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] {b : Basis ι K H} (hb : Fits b t)

namespace Pair
variable {B : Type*} [Ring B] [Algebra K B] (P : Pair t (read b) B)

include hb in
theorem reorder (h r : ι) :
    P.A r * P.R h = ∑ s : Step ι, factor b t h r s •
      (P.R (outA s) * P.A (outC s)) := by
  let F : H →ₗ[K] (ι → B) := b.constr K fun h r => P.A r * P.R h
  have e (a q : ι) : twist b F LinearMap.id (b a) q =
      ∑ u, ∑ v, ∑ g, (comul (read b) a u v * (t.mulCoeff u g q : K)) •
        (P.R v * P.A g) := by
    rw [twist_coord]
    simp only [F,Basis.constr_basis,LinearMap.id_apply,hb.2]
    exact P.mixed a q
  have h₁ := congrFun (untwist b F (b h)) r
  rw [twist_coord] at h₁
  simp only [e,Finset.smul_sum,smul_smul,F,Basis.constr_basis] at h₁
  simp only [Step,Fintype.sum_prod_type,factor,outA,outC]
  exact h₁.symm

def mon (a : ι × ι) := P.R a.1 * P.A a.2
def span := Submodule.span K (Set.range P.mon)

theorem mon_mem (i j : ι) : P.R i * P.A j ∈ P.span :=
  Submodule.subset_span (Set.mem_range_self (i,j))

theorem r_mem (i : ι) : P.R i ∈ P.span := by
  rw [← mul_one (P.R i),← P.counital]
  simp only [Finset.mul_sum,mul_smul_comm]
  exact P.span.sum_mem fun j _ => P.span.smul_mem _ (P.mon_mem _ j)

theorem a_mem (i : ι) : P.A i ∈ P.span := by
  rw [← one_mul (P.A i),← P.unit]
  simp only [Finset.sum_mul,smul_mul_assoc]
  exact P.span.sum_mem fun j _ => P.span.smul_mem _ (P.mon_mem j _)

theorem one_mem : (1:B) ∈ P.span := by
  rw [← P.unit]
  exact P.span.sum_mem fun j _ => P.span.smul_mem _ (P.r_mem j)

include hb in
theorem mon_mul (a u : ι × ι) : P.mon a * P.mon u ∈ P.span := by
  unfold mon
  rw [← mul_assoc,mul_assoc (P.R a.1),P.reorder hb]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  refine P.span.sum_mem fun s _ => P.span.smul_mem _ ?_
  rw [← mul_assoc,mul_assoc (P.R a.1 * _),P.mul,P.co]
  simp only [Finset.sum_mul,smul_mul_assoc]
  simp only [Finset.mul_sum,mul_smul_comm,Finset.smul_sum]
  exact P.span.sum_mem fun i _ => P.span.sum_mem fun j _ =>
    P.span.smul_mem _ (P.span.smul_mem _ (P.mon_mem i j))

include hb in
theorem mul_mem {x y : B} (hx : x ∈ P.span) (hy : y ∈ P.span) : x * y ∈ P.span := by
  unfold span at hx hy
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ P.span) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨a,rfl⟩ ⟨u,rfl⟩
    exact P.mon_mul hb a u
  · intros; rw [zero_mul]; exact P.span.zero_mem
  · intros; rw [mul_zero]; exact P.span.zero_mem
  · intro x y z _ _ _ h k; rw [add_mul]; exact P.span.add_mem h k
  · intro x y z _ _ _ h k; rw [mul_add]; exact P.span.add_mem h k
  · intro r x y _ _ h; rw [smul_mul_assoc]; exact P.span.smul_mem _ h
  · intro r x y _ _ h; rw [mul_smul_comm]; exact P.span.smul_mem _ h
end Pair

include hb in
theorem span_top : (universal t (read b)).span = ⊤ := by
  let P := universal t (read b)
  let f := RingQuot.mkAlgHom K (Rel t (read b))
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨u,rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel t (read b)) x
  refine FreeAlgebra.induction K (ι ⊕ ι) (motive := fun z => f z ∈ P.span) ?_ ?_ ?_ ?_ u
  · intro r
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    exact P.span.smul_mem _ P.one_mem
  · rintro (i | i)
    · exact P.r_mem i
    · exact P.a_mem i
  · intro a c ha hc
    rw [map_mul]
    exact P.mul_mem hb ha hc
  · intro a c ha hc
    rw [map_add]
    exact P.span.add_mem ha hc

include hb in
theorem finite_presented : Module.Finite K (Presented t (read b)) := by
  haveI : Module.Finite K (universal t (read b)).span :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  exact Module.Finite.of_surjective (universal t (read b)).span.subtype
    (by intro x; exact ⟨⟨x,by rw [span_top hb]; trivial⟩,rfl⟩)

section
variable {x : Slot ι → K}

theorem induction {p : Presented t x → Prop}
    (base : ∀ r, p (algebraMap K _ r)) (r : ∀ i, p (genR t x i)) (a : ∀ i, p (genA t x i))
    (mul : ∀ u v, p u → p v → p (u*v)) (add : ∀ u v, p u → p v → p (u+v))
    (z : Presented t x) : p z := by
  obtain ⟨u,rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel t x) z
  refine FreeAlgebra.induction K (ι ⊕ ι)
    (motive := fun z => p (RingQuot.mkAlgHom K (Rel t x) z)) ?_ ?_ ?_ ?_ u
  · intro c; rw [AlgHom.commutes]; exact base c
  · rintro (i|i)
    · exact r i
    · exact a i
  · intro y w hy hw; rw [map_mul]; exact mul _ _ hy hw
  · intro y w hy hw; rw [map_add]; exact add _ _ hy hw

theorem hom_eq {B : Type*} [Ring B] [Algebra K B] {f g : Presented t x →ₐ[K] B}
    (r : ∀ i, f (genR t x i) = g (genR t x i))
    (a : ∀ i, f (genA t x i) = g (genA t x i)) : f = g := by
  apply AlgHom.ext
  refine induction (p := fun z => f z = g z) ?_ r a ?_ ?_
  · intro c; rw [AlgHom.commutes,AlgHom.commutes]
  · intro y w hy hw; rw [map_mul,map_mul,hy,hw]
  · intro y w hy hw; rw [map_add,map_add,hy,hw]

end
end LeanK6.Power.Half.Double
