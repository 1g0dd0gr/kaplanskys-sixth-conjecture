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

public import LeanK6.SphereIntegrality.Arithmetic.Regular
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Test of the invariant on an irreducible affine subfamily with an arbitrary index set. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Set
variable {K X B : Type*} [Field K]
    (A : Subalgebra K (X → K)) (s : Set X)

def restrict : A →ₐ[K] (s → K) where
  toFun a x := a.val x.val
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def vanishing : Ideal A := RingHom.ker (restrict A s).toRingHom

theorem vanishing_iff (a : A) :
    a ∈ vanishing A s ↔ ∀ x ∈ s, a.val x = 0 :=
  ⟨fun h x hx => congrFun (RingHom.mem_ker.mp h) ⟨x,hx⟩,
    fun h => RingHom.mem_ker.mpr (funext fun x => h x.val x.property)⟩

theorem finite_of_constant [Algebra.FiniteType K A] (f : X → B)
    (h : ∀ s : Set X, s.Nonempty → IsDomain (restrict A s).range →
      ∀ x y : s, f x.val = f y.val) :
    (range f).Finite := by
  by_contra h0
  let P : Set (Ideal A) := {I | ∃ t : Set X, (f '' t).Infinite ∧ I = vanishing A t}
  have H : P.Nonempty :=
    ⟨vanishing A univ,univ,by rw [image_univ]; exact h0,rfl⟩
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨_,⟨t,ht,rfl⟩,maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (show IsNoetherian A A from inferInstance) P H
  let zeroSet (a : A) := {x ∈ t | a.val x = 0}
  have allZero (a : A) (ha : (f '' zeroSet a).Infinite) : restrict A t a = 0 := by
    have le : vanishing A t ≤ vanishing A (zeroSet a) := fun b hb =>
      (vanishing_iff _ _ _).mpr fun x hx => (vanishing_iff _ _ _).mp hb x hx.1
    have e := le.eq_or_lt.resolve_right (maximal _ ⟨_,ha,rfl⟩)
    apply (RingHom.mem_ker (f:=(restrict A t).toRingHom)).mp
    change a ∈ vanishing A t
    rw [e,vanishing_iff]
    exact fun x hx => hx.2
  have nt : t.Nonempty := by
    obtain ⟨_,x,hx,_⟩ := ht.nonempty
    exact ⟨x,hx⟩
  letI : Nonempty t := nt.to_subtype
  have nz : NoZeroDivisors (restrict A t).range := by
    constructor
    intro a b hab
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨y,hy⟩ := b.property
    change restrict A t x = a.val at hx
    change restrict A t y = b.val at hy
    have split : t = zeroSet x ∪ zeroSet y := by
      ext z
      refine ⟨fun hz => ?_,fun hz => hz.elim And.left And.left⟩
      have eq : x.val z * y.val z = 0 := by
        change restrict A t x ⟨z,hz⟩ * restrict A t y ⟨z,hz⟩ = _
        rw [hx,hy]
        exact congrFun (congrArg Subtype.val hab) ⟨z,hz⟩
      exact (mul_eq_zero.mp eq).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
    rw [split,image_union,infinite_union] at ht
    exact ht.imp (fun hy' => Subtype.ext (hx.symm.trans (allZero x hy')))
      (fun hy' => Subtype.ext (hy.symm.trans (allZero y hy')))
  have d := NoZeroDivisors.to_isDomain (restrict A t).range
  apply ht
  apply Set.Subsingleton.finite
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact h t nt d ⟨x,hx⟩ ⟨y,hy⟩

open Polynomial

theorem scalar {R : Type*} [CommRing R] [IsDomain R] [Algebra K R] [IsAlgClosed K]
    (z : R) (h : IsAlgebraic K z) : ∃ a : K, algebraMap K R a = z := by
  have hm : (minpoly K z).leadingCoeff = 1 := minpoly.monic h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral)
  have he := minpoly.aeval K z
  rw [eq_X_add_C_of_degree_eq_one hd, hm, C_1,one_mul,aeval_add,aeval_X,aeval_C,
    add_eq_zero_iff_eq_neg] at he
  exact ⟨-_,(map_neg _ _).trans he.symm⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
