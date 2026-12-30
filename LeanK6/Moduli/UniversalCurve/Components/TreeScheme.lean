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

public import LeanK6.Moduli.UniversalCurve.Fibers.ChangeAtlas
public import LeanK6.Moduli.UniversalCurve.StableFamilies.ProperModuli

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


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open AlgebraicGeometry

variable {m : ℕ} (hm : 2 ≤ m) {T U : Tree m}

def treeSwitch (h : T.join = U.join) : baseAt T ⟶ baseAt U :=
  parameter U (raw T) (by rw [Data.Fits,← h]; exact fits _)

theorem switch_formula (h : T.join = U.join) (f : X ⟶ baseAt T) :
    entry U (f ≫ treeSwitch h) = entry T f := by
  rw [← entry_natural,treeSwitch,realizes]
  rfl

theorem switch_inv (h : T.join = U.join) : treeSwitch h ≫ treeSwitch h.symm = 𝟙 _ := by
  apply entry_injective
  rw [switch_formula,treeSwitch,realizes]
  rfl

def switchIso (h : T.join = U.join) : baseAt T ≅ baseAt U where
  hom := treeSwitch h
  inv := treeSwitch h.symm
  hom_inv_id := switch_inv h
  inv_hom_id := switch_inv h.symm

def baseChart (T : Tree m) : space (baseAt T) ⟶ M m :=
  send (treeSwitch (tree_join (index T)).symm) ≫ (coarse m).into (index T)

include hm in
theorem classify_baseChart (T : Tree m) (f : X ⟶ baseAt T) :
    classify hm X (send f ≫ baseChart T) = entry T f := by
  rw [baseChart,← Category.assoc,← send_comp,classify_chart,switch_formula]

theorem base_open (T : Tree m) : IsOpenImmersion (baseChart T).left := by
  let e : baseAt T ≅ baseAt (tree (index T)) := switchIso (tree_join (index T)).symm
  let g := (algSpec (CommRingCat.of ℂ) ⋙ Over.forget _).mapIso e
  change IsOpenImmersion (g.hom ≫ ((coarse m).into (index T)).left)
  infer_instance

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
