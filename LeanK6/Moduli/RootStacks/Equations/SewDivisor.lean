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

public import LeanK6.Moduli.UniversalCurve.Clutching.BandPower
public import LeanK6.Moduli.RootStacks.Equations.SewAssignments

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

open Grafted
variable {G' : Tree n} {T T' : Tree m}


namespace Band
variable (J : Join t s n a)


theorem generic_zero (x : Coarse G R) (V : G.Node) (h : x.normal V = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A), Detected A ∧
      ∃ (z : Coarse G A) (f : A →+* R), z.push f = x ∧ z.normal V = 0 := by
  obtain ⟨A,_,_,d,u,g,rfl⟩ := x.generic
  let w (W : G.Node) := if W = V then 0 else u.normal W
  have e : g ∘ w = g ∘ u.normal := by
    funext W
    by_cases b : W = V
    · subst W
      simp only [Function.comp_apply,w,ite_true,map_zero]
      exact h.symm
    simp [w,b]
  have hu : IsUnit (g (denominator u.shape w)) := by
    rw [denominator_map,e,← denominator_map]
    exact u.admissible.map g
  obtain ⟨B,_,_,db,i,f,hi,fi⟩ := d.factor _ g hu
  rw [denominator_map] at hi
  refine ⟨B,inferInstance,inferInstance,db,⟨i ∘ u.shape,i ∘ w,hi⟩,f,
    Coarse.ext ?_ ?_,?_⟩
  · exact congrArg (fun j : A →+* R => j ∘ u.shape) fi
  · exact (congrArg (fun j : A →+* R => j ∘ w) fi).trans e
  change i (w V) = 0
  simp [w]

theorem vanishes (x : Coarse G ℂ) (P : Cut n) :
    x.sectionAt (.inr P) = 0 ↔ P.val ∈ x.curve.clusters := by
  obtain ⟨u,e⟩ := forget_surjective 1 x.curve
  have h : u ∈ G.vicinity := mem_locus.mp (e.symm ▸ x.curve_mem)
  rw [← local_one e,← e]
  exact P.zero h

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)]

theorem weld_get (g : Grafted J C D G) (z : Coarse G R) (h : z.sectionAt (node J) = 0) :
    weld g (getL g z) (getR g z) = z :=
  Ratios.Clutch.regraft g z h

omit [Algebra ℂ R] in
theorem exists_graft (z : Coarse G R) (h : z.sectionAt (node J) = 0) [Nontrivial R] :
    ∃ (C : Tree t) (D : Tree s), Grafted J C D G := by
  have w : G.classOf ∈ boundary J := by
    change (seamCut J).val ∈ G.vertices
    by_contra e
    exact one_ne_zero ((z.section_outside (seamCut J) e).symm.trans h)
  obtain ⟨C,e⟩ : ∃ C : Tree t, C.classOf = Curves.retain (outMap J) G.classOf :=
    Quotient.exists_rep _
  obtain ⟨D,k⟩ : ∃ D : Tree s, D.classOf = Curves.retain (inMap J) G.classOf :=
    Quotient.exists_rep _
  have q : clutch J C.classOf D.classOf = G.classOf := by rw [e,k,regraft J w]
  exact (show ∃ (C : Tree t) (D : Tree s), Grafted J C D G from
    ⟨C,D,(congrArg Curves.coords q.symm).trans (clutch_coords _ _ _)⟩)

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
