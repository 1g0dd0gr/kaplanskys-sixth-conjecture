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

public import LeanK6.Moduli.RootStacks.Equations.Common
public import LeanK6.Moduli.MarkedSpheres.Parents

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

theorem generic_pair (x : Coarse C R) (y : Coarse D R) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A), Detected A ∧
      ∃ (u : Coarse C A) (v : Coarse D A) (f : A →+* R), u.push f = x ∧ v.push f = y := by
  obtain ⟨A,_,_,d,z,g,e⟩ := Detected.tuple
    (Sum.elim (Sum.elim x.shape x.normal) (Sum.elim y.shape y.normal))
  let a : C.Free → A := fun i => z (.inl (.inl i))
  let b : C.Node → A := fun i => z (.inl (.inr i))
  let c : D.Free → A := fun i => z (.inr (.inl i))
  let l : D.Node → A := fun i => z (.inr (.inr i))
  have ga : g ∘ a = x.shape := funext fun k => congrFun e (.inl (.inl k))
  have gb : g ∘ b = x.normal := funext fun k => congrFun e (.inl (.inr k))
  have gc : g ∘ c = y.shape := funext fun k => congrFun e (.inr (.inl k))
  have gl : g ∘ l = y.normal := funext fun k => congrFun e (.inr (.inr k))
  have h : IsUnit (g (denominator a b * denominator c l)) := by
    rw [map_mul,denominator_map,denominator_map,ga,gb,gc,gl];exact x.admissible.mul y.admissible
  obtain ⟨B,_,_,db,i,f,hi,fi⟩ := d.factor _ g h
  rw [map_mul,denominator_map,denominator_map,IsUnit.mul_iff] at hi
  refine ⟨B,inferInstance,inferInstance,db,⟨i ∘ a,i ∘ b,hi.1⟩,⟨i ∘ c,i ∘ l,hi.2⟩,
    f,Coarse.ext ?_ ?_,Coarse.ext ?_ ?_⟩
  · exact (congrArg (fun j : A →+* R => j ∘ a) fi).trans ga
  · exact (congrArg (fun j : A →+* R => j ∘ b) fi).trans gb
  · exact (congrArg (fun j : A →+* R => j ∘ c) fi).trans gc
  · exact (congrArg (fun j : A →+* R => j ∘ l) fi).trans gl

theorem generic_common {x : Coarse C R} {y : Coarse D R} {x' : Coarse C' R} {y' : Coarse D' R}
    (h : x.Common x') (k : y.Common y') :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A), Detected A ∧
      ∃ (u : Coarse C A) (v : Coarse D A) (u' : Coarse C' A) (v' : Coarse D' A),
        u.Common u' ∧ v.Common v' ∧ ∃ f : A →+* R,
          u.push f = x ∧ v.push f = y ∧ u'.push f = x' ∧ v'.push f = y' := by
  obtain ⟨A,_,_,d,u,v,g,rfl,rfl⟩ := generic_pair x y
  have b : IsUnit (g ((overlap C C').val u * (overlap D D').val v)) := by
    rw [map_mul,Test.map,Test.map]
    exact IsUnit.mul h.meets k.meets
  obtain ⟨B,_,_,db,i,f,hi,e⟩ := d.factor _ g b
  rw [map_mul,Test.map,Test.map,IsUnit.mul_iff] at hi
  refine ⟨B,inferInstance,inferInstance,db,u.push i,v.push i,(u.push i).move C' hi.1,
    (v.push i).move D' hi.2,⟨hi.1,rfl⟩,⟨hi.2,rfl⟩,f,
    congrArg (fun j => u.push j) e,congrArg (fun j => v.push j) e,?_,?_⟩
  · rw [Coarse.move_map]
    exact (show ∀ {x₁ x₂ : Coarse C R} (a : x₁.Meets C') (b : x₂.Meets C'), x₁ = x₂ →
      x₁.move C' a = x₂.move C' b from by rintro _ _ _ _ rfl; rfl)
      _ h.meets (congrArg (fun j => u.push j) e) |>.trans h.eq.symm
  · rw [Coarse.move_map]
    exact (show ∀ {x₁ x₂ : Coarse D R} (a : x₁.Meets D') (b : x₂.Meets D'), x₁ = x₂ →
      x₁.move D' a = x₂.move D' b from by rintro _ _ _ _ rfl; rfl)
      _ k.meets (congrArg (fun j => v.push j) e) |>.trans k.eq.symm

end Sew

end LeanK6.Divisibility.RootAlgebra
end
