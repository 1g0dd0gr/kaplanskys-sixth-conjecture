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

public import LeanK6.Moduli.RootStacks.Equations.Bundle
public import LeanK6.Moduli.RootStacks.Equations.Continuous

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


theorem continuous_evaluation {X : Affine} (a : X.Coord) :
    Continuous fun x : X.C => Affine.evaluate x a := by
  obtain ⟨u,e⟩ := (continuous_pt (A := X) id).mp continuous_id
  refine (Affine.evaluate u a).continuous.congr fun x => ?_
  change ((ev x).comp (Affine.evaluate u)) a = _
  rw [Affine.comp_evaluate,e]
  rfl

variable (A : I → Affine)

def extract (i : I) (x : (space A).C) (j : (A i).I) : ℂ :=
  Affine.evaluate x (equiv A (Pi.single i ((A i).universal.val j)))

theorem extract_inc (i : I) (x : (A i).C) : extract A i ((inc A i).app x) = x.val := by
  funext j
  rw [extract,inc_eval,AlgHom.comp_apply,proj_apply,Pi.single_eq_same,Affine.evaluate_coord]

theorem inc_open (i : I) : IsOpenMap (inc A i).map := by
  intro s hs
  obtain ⟨v,o,e⟩ := isOpen_induced_iff.mp hs
  have c : Continuous fun x : (space A).C => tag A x i := continuous_evaluation _
  have g : Continuous (extract A i) := continuous_pi fun j => continuous_evaluation _
  have d : (inc A i).map '' s =
      {x : (space A).C | tag A x i ≠ 0} ∩ extract A i ⁻¹' v := by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨fun hz => one_ne_zero ((tag_same A i y).symm.trans hz),by
        change extract A i ((inc A i).app y) ∈ v
        rw [extract_inc]
        exact (show y ∈ Subtype.val ⁻¹' v from e.symm ▸ h)⟩
    · rintro ⟨h,w⟩
      obtain ⟨y,rfl⟩ := factor A x i (isUnit_iff_ne_zero.mpr h)
      refine ⟨y,?_,rfl⟩
      change extract A i ((inc A i).app y) ∈ v at w
      rw [extract_inc] at w
      rw [← e]; exact w
  rw [d]
  exact (isOpen_ne_fun c continuous_const).inter (o.preimage g)

def inject (z : Σ i, (A i).C) : (space A).C := (inc A z.1).app z.2

theorem inject_bijective : Function.Bijective (inject A) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e := disjoint A x y h
    subst j
    exact congrArg (Sigma.mk i) (inc_injective A i h)
  · intro x
    obtain ⟨i,y,e⟩ := factor_domain A x
    exact ⟨⟨i,y⟩,e⟩

def complex : (Σ i, (A i).C) ≃ₜ (space A).C :=
  (Equiv.ofBijective (inject A) (inject_bijective A)).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => regular_continuous (inc A i))
    (isOpenMap_sigma.mpr fun i => inc_open A i)

theorem complex_apply (i : I) (x : (A i).C) : complex A ⟨i,x⟩ = (inc A i).app x := rfl

end Gather

end LeanK6.Divisibility.RootAlgebra
end
