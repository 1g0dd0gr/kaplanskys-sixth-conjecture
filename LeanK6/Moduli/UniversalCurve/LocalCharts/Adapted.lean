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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.UniversalAtlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {X Y Z : Site} {a : Data m X.unop}
variable (hm : 2 ≤ m) (h : a.Fits T) (q : Slot T)

include hm

theorem cover_of_lift (x : Family m X) (y : CrossRatios (m+1) X)
    (e : forget y = x.value) : x.adapted ∈ etaleTopology X := by
  obtain ⟨P,c,d⟩ := forgetting_chart hm y
  apply etaleTopology.transitive c
  intro Y f hf
  obtain ⟨b,U,k,r,z,hb,_⟩ := d f hf
  rw [e] at hb
  refine etaleTopology.superset_covering ?_ (etaleTopology.pullback_stable f x.cover)
  intro Z g hg
  have a : (b.push g.unop.hom.toRingHom).Rel (x.data (g ≫ f) hg) :=
    ((Family.eq_iff (x.restrict f) (Family.single b)).mp hb g hg trivial).symm
  refine ⟨hg,index U,?_⟩
  intro i j h n hn
  rw [tree_join] at hn
  exact ((k.push g.unop.hom.toRingHom).transfer a) i j h n hn

theorem adapted_cover (x : Family m X) : x.adapted ∈ etaleTopology X :=
  cover_of_lift hm x (oneMore m X (mark none x.value))
    ((projection_eq _).trans (mark_projects none x.value))

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
