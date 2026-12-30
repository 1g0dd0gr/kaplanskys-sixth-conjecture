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

public import LeanK6.Moduli.RootStacks.Ratios.Ordinary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Ordinary

variable (X : Family m S)

def localChart (f : T ⟶ S) (h : X.adapted f) : Local m 1 T :=
  atlasPt (slice h.choose_spec.choose_spec.chart)

theorem represents (f : T ⟶ S) (h : X.adapted f) :
    (entries (localChart X f h)).Rel (X.data f h.choose) := by
  rw [localChart,entries_atlasPt,base]
  exact h.choose_spec.choose_spec.represents

variable [Fact (2 ≤ m)]

def sectionOf : Section (roots m 1) S where
  domain := X.adapted
  cover := X.adapted_cover
  obj f h := localChart X f h
  change f h g := by
    apply arrow
    rw [entries_pull]
    exact ((represents X f h).push g.unop.hom.toRingHom).trans
      ((X.change f h.choose g).trans (represents X (g ≫ f) _).symm)
  self _ _ := local_unique _ _
  cocycle _ _ _ _ := local_unique _ _

theorem section_value : (underlying (sectionOf X)).value = X.value :=
  (Family.eq_iff _ _).mpr fun f h _ => represents X f h

theorem surjective : Function.Surjective
    (fun X : Section (roots m 1) S => (underlying X).value) :=
  fun x => Quotient.inductionOn x fun Y => ⟨sectionOf Y,section_value Y⟩

instance equivalence : (forget m 1 S).IsEquivalence where
  faithful := (full m S).faithful
  full := (full m S).full
  essSurj := ⟨fun x => by
    obtain ⟨Y,h⟩ := surjective x.as
    exact ⟨Y,⟨eqToIso (congrArg Discrete.mk h)⟩⟩⟩

def comparison (m : ℕ) [Fact (2 ≤ m)] (S : Site) :
    (rootStack m 1).space.fiber S.unop ≌ Discrete (CrossRatios m S) :=
  (forget m 1 S).asEquivalence

end Ordinary

end LeanK6.Divisibility.RootAlgebra.Ratios
end
