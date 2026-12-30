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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsDescent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace LocalModels

variable {m : ℕ} {hm : 2 ≤ m} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {E F : SchemeOver} {u : D ⟶ B} {v : E ⟶ B}

variable {I : Type*} {U : I → SchemeOver} (t : ∀ i, U i ⟶ B)
variable (cover : ∀ b : B.left, ∃ i, b ∈ Set.range (t i).left)
variable (h : ∀ i, Nonempty (Chart hm p s (t i)))

theorem family (k : Sieve.ofArrows U t ∈ topology B)
    (a : ∀ i, Nonempty (Chart hm p s (t i))) : Covered hm p s := by
  refine topology.superset_covering ?_ k
  rw [Sieve.ofArrows,Sieve.generate_le_iff]
  rintro D _ ⟨i⟩
  exact a i

include cover h

theorem fppf [∀ i, Flat (t i).left] [∀ i, LocallyOfFinitePresentation (t i).left] :
    Covered hm p s := by
  refine family t ?_ h
  rw [topology,GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
  apply Scheme.fppfTopology_le_fpqcTopology
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.fppfPrecoverage,Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨cover,fun i => ⟨inferInstance,inferInstance⟩⟩

theorem etale [∀ i, Etale (t i).left] : Covered hm p s :=
  fppf t cover h

theorem zariski [∀ i, IsOpenImmersion (t i).left] : Covered hm p s :=
  fppf t cover h

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
