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

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Affine dimension and proper closed subsets (§5.4)

We use transcendence degree as the dimension of an irreducible affine
variety. A dominant correspondence with finite fibres over the second
orbit supplies algebraicity over its ring of coordinates.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open Algebra MvPolynomial Cardinal

universe u
variable {k : Type*} [Field k] {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    [IsDomain A] [IsDomain B] [IsDomain D] [Algebra k A] [Algebra k B] [Algebra k D]

omit [IsDomain B] in
theorem zero_of_surjection {ι : Type*} (f : A →ₐ[k] B) (x : ι → A)
    (hi : AlgebraicIndependent k (f ∘ x))
    (hb : IsTranscendenceBasis k x) (a : A) (ha : f a = 0) : a = 0 := by
  by_contra hn
  have halg := hb.isAlgebraic.isAlgebraic a
  obtain ⟨r,hr,b,he⟩ := halg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  have hr0 : f (r : A) = 0 := by
    change f (algebraMap (adjoin k (Set.range x)) A r) = 0
    rw [he,map_mul,ha,zero_mul]
  have hm : (r : A) ∈ (aeval x : MvPolynomial ι k →ₐ[k] A).range :=
    (adjoin_range_eq_range_aeval k x).le r.property
  obtain ⟨P,hP⟩ := hm
  change aeval x P = (r : A) at hP
  have hcomp : aeval (f ∘ x) = f.comp (aeval x) := by ext; simp
  have hz : P = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hi
    rw [hcomp,map_zero,AlgHom.comp_apply,hP,hr0]
  exact hr (Subtype.ext (by rw [← hP,hz,map_zero]; rfl))

/-- A proper closed irreducible subset has smaller dimension. -/
theorem injective_of_dim [FiniteType k A] (f : A →ₐ[k] B)
    (hf : Function.Surjective f) (hd : trdeg k A ≤ trdeg k B) :
    Function.Injective f := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k B
  choose x hx using fun z : s => hf (z : B)
  have hi : AlgebraicIndependent k (f ∘ x) := by
    rw [show f ∘ x = (Subtype.val : s → B) from funext hx]
    exact hs.1
  have hb := (hi.of_comp f).isTranscendenceBasis_of_trdeg_le
    (trdeg_lt_aleph0_of_finiteType (R := k) (S := A)) (hd.trans_eq hs.cardinalMk_eq_trdeg.symm)
  intro a b he
  exact sub_eq_zero.mp (zero_of_surjection f x hi hb _ (by rw [map_sub,he,sub_self]))

/-- Compare dimensions inside the common group on which the coordinate
functions of both orbit maps are regular. -/
theorem dim_le (X Y : Subalgebra k D) (h : ∀ x : X, IsAlgebraic Y (x : D)) :
    trdeg k X ≤ trdeg k Y := by
  let C := Subalgebra.algebraicClosure Y D
  let i : X →ₐ[k] C := X.val.codRestrict (C.restrictScalars k) (fun x => h x)
  have he : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun t : C => (t : D)) e)
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k Y
  have hb : IsTranscendenceBasis k (algebraMap Y C ∘ (Subtype.val : s → Y)) :=
    hs.algebraMap_comp
  exact (trdeg_le_of_injective i he).trans_eq
    (hb.cardinalMk_eq_trdeg.symm.trans hs.cardinalMk_eq_trdeg)

end LeanK6.Closure
