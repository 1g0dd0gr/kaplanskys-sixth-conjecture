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

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

namespace Gather

variable {I : Type} [Finite I] (A : I → Affine) {n : ℕ}

theorem smooth (h : ∀ i, Algebraic.Smooth (A i) n) : Algebraic.Smooth (space A) n := by
  apply Algebraic.Smooth.of_formallySmooth
  · have (i : I) : Algebra.Smooth ℂ (A i).Coord := (h i).algebraic
    have : Algebra.FormallySmooth ℂ (Product A) := inferInstance
    exact Algebra.FormallySmooth.of_equiv (equiv A)
  · intro x
    obtain ⟨i,y,rfl⟩ := factor_domain A x
    have e := Etale.of_ringHomEtale _ (inc_etale A i)
    have g := e.tangentDim y (n := Module.finrank ℂ
      ((space A).tangentSpace ((inc A i).app y))) rfl
    exact Eq.trans (Eq.symm g) ((h i).tangentDim y)

end Gather

namespace Bundle

theorem smooth (m r : ℕ) (hm : 2 ≤ m) : Algebraic.Smooth (objects m r) (m-2) :=
  Gather.smooth _ fun _ => chart_smooth _ _ hm

theorem arrows_smooth (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Algebraic.Smooth (arrows m r) (m-2) :=
  (smooth m r Fact.out).of_etale (source m r) (source_etale m r)

end Bundle

end LeanK6.Divisibility.RootAlgebra
end
