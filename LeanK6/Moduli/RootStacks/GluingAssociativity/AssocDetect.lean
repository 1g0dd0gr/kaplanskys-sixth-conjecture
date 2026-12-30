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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocComplex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]


namespace Plan
variable {ι : Type} {d : ι → ℕ} {P Q : Plan d n}
    {T : ∀ i, Tree (d i)} {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]

theorem generic_tuple [Finite ι] (x : ∀ i, Coarse (T i) R) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A), Detected A ∧
      ∃ (u : ∀ i, Coarse (T i) A) (f : A →+* R), (fun i => (u i).push f) = x := by
  let _ := Fintype.ofFinite ι
  obtain ⟨A,_,_,d',z,g,e⟩ := Detected.tuple
    (fun p : Σ i, ((T i).Free ⊕ (T i).Node) => Sum.elim (x p.1).shape (x p.1).normal p.2)
  let a : ∀ i, (T i).Free → A := fun i j => z ⟨i,.inl j⟩
  let b : ∀ i, (T i).Node → A := fun i j => z ⟨i,.inr j⟩
  have ga (i) : g ∘ (a i) = (x i).shape := funext fun j => congrFun e ⟨i,.inl j⟩
  have gb (i) : g ∘ (b i) = (x i).normal := funext fun j => congrFun e ⟨i,.inr j⟩
  have h : IsUnit (g (∏ i, denominator (a i) (b i))) := by
    rw [map_prod,IsUnit.prod_univ_iff]
    intro i
    rw [denominator_map, ga, gb]
    exact (x i).admissible
  obtain ⟨B,_,_,db,u,f,hu,fu⟩ := d'.factor _ g h
  rw [map_prod,IsUnit.prod_univ_iff] at hu
  refine ⟨B,inferInstance,inferInstance,db,
    fun i => ⟨u ∘ a i, u ∘ b i,denominator_map u (a i) (b i) ▸ hu i⟩,f,?_⟩
  exact funext fun i => Coarse.ext
    ((congrArg (fun j : A →+* R => j ∘ a i) fu).trans (ga i))
    ((congrArg (fun j : A →+* R => j ∘ b i) fu).trans (gb i))

theorem Same.common [Finite ι] (e : Same P Q) (x : ∀ i, Coarse (T i) R) :
    (P.shape x).Common (Q.shape x) := by
  obtain ⟨A,_,_,d',u,f,rfl⟩ := generic_tuple x
  rw [← shape_map, ← shape_map]
  apply Coarse.Common.push
  apply detected_common d'
  intro g
  rw [shape_map,shape_map, Coarse.Common.complex, shape_complex, shape_complex, e.coarse]


theorem adjust_map' (P : Plan d n) (x : ∀ i, Coarse (T i) R) (f : R →+* S)
    (k : Index n) :
    Units.map f.toMonoidHom (P.adjust x k) = P.adjust (fun i => (x i).push f) k :=
  congrFun (P.adjust_map x f) k

variable [Fact (2 ≤ n)] [Finite ι]

theorem Same.weight_map (e : Same P Q) (x : ∀ i, Coarse (T i) R)
    (f : R →+* S) (k : Index n) :
    Units.map f.toMonoidHom ((e.common x).weight Fact.out k) =
      (e.common (fun i => (x i).push f)).weight Fact.out k := by
  rw [Coarse.Common.weight_push]
  congr 1 <;> exact shape_map _ _ _

theorem Same.adjust_eq [∀ i, Fact (2 ≤ d i)] (e : Same P Q) (x : ∀ i, Coarse (T i) R)
    (k : Index n) (b : Live (P.tree T) k) :
    P.adjust x k = (e.common x).weight Fact.out k * Q.adjust x k := by
  obtain ⟨A,_,_,d',u,f,rfl⟩ := generic_tuple x
  have l : P.adjust u k = (e.common u).weight Fact.out k * Q.adjust u k := by
    apply Units.ext
    apply d'.equal
    intro g
    suffices h : Units.map g.toMonoidHom (P.adjust u k) =
      Units.map g.toMonoidHom ((e.common u).weight Fact.out k * Q.adjust u k) from
        congrArg Units.val h
    rw [adjust_map',map_mul,adjust_map',e.weight_map]
    exact e.complex_adjust _ _ k b
  rw [← adjust_map',l,map_mul,e.weight_map,adjust_map']

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
