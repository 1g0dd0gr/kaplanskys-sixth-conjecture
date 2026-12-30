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

public import LeanK6.Moduli.RootStacks.Equations.Tags
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Site
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic
open scoped Classical

namespace Gather

variable {I J : Type} [Finite I] [Finite J]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]


open CategoryTheory Algebraic.Fibered

theorem basic_open (t : R) (p : Ideal R) (hp : p.IsPrime) (h : t ∉ p) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (f : R →ₐ[ℂ] B),
    IsUnit (f t) ∧ f.toRingHom.Etale ∧ ∃ q : Ideal B, q.IsPrime ∧ q.comap f.toRingHom = p := by
  let B := Localization.Away t
  have d := (Ideal.disjoint_powers_iff_notMem_of_isPrime t).mpr h
  exact ⟨B,inferInstance,inferInstance,IsScalarTower.toAlgHom ℂ R B,
    IsLocalization.Away.algebraMap_isUnit t,RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_isLocalizationAway t),Ideal.map (algebraMap R B) p,
    IsLocalization.isPrime_of_isPrime_disjoint _ B p hp d,
    IsLocalization.under_map_of_isPrime_disjoint _ B hp d⟩

variable (A : I → Affine) {Z : Site}

def sieve (x : (space A).Pt Z.unop) : Sieve Z where
  arrows := fun {Y} f => ∃ i : I, ∃ y : (A i).Pt Y.unop,
    (inc A i).app y = Affine.push f.unop.hom x
  downward_closed := by
    rintro Y W f ⟨i,y,e⟩ g
    exact ⟨i,Affine.push g.unop.hom y,((inc A i).push_app _ y).symm.trans
      (congrArg (Affine.push g.unop.hom) e)⟩

theorem jointly (x : (space A).Pt Z.unop) : JointlyEtale (sieve A x) := by
  intro p hp
  have e : ∃ i, tag A x i ∉ p := by
    by_contra! h
    exact hp.ne_top (top_unique ((tag_span A x) ▸
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))))
  obtain ⟨i,hi⟩ := e
  obtain ⟨B,_,_,f,hf,he,q,hq,k⟩ := basic_open _ p hp hi
  obtain ⟨y,hy⟩ := factor A (Affine.push f x) i (by rw [tag_push]; exact hf)
  exact ⟨Opposite.op (CommAlgCat.of ℂ B),(CommAlgCat.ofHom f).op,⟨i,y,hy⟩,he,q,hq,k⟩

theorem covering (x : (space A).Pt Z.unop) : sieve A x ∈ etaleTopology Z :=
  covers_etale _ _ (jointly A x)

end Gather

end LeanK6.Divisibility.RootAlgebra
end
