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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.OrdinaryModuli

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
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

variable {m : ℕ} (hm : 2 ≤ m)

namespace Pointed

variable (Y : Pointed m B)

theorem stable : StableFamily hm Y.p Y.s :=
  Classification.stable Y.axes hm Y.isSection Y.degree

def charts (t : space X ⟶ B) : Family m X :=
  @Classification.charts _ _ _ _ _ _ Y.axes hm (Y.stable hm).flat
    (Y.stable hm).presentation (Y.stable hm).proper
    (Classification.admissible Y.axes hm Y.degree) t

theorem charts_value (t : space X ⟶ B) :
    (Y.charts hm t).value = classify hm X (t ≫ Y.base hm) := by
  rw [base,Comparison.base_test,charts,Classification.charts_value]

end Pointed

def realized (x : CrossRatios m X) : Pointed m (space X) :=
  ((LocalModels.moduli hm).inverse.obj (Over.mk ((classify hm X).symm x))).enrich
    (projection_unique hm)

theorem realized_base (x : CrossRatios m X) :
    (realized hm x).base hm = (classify hm X).symm x :=
  (LocalModels.OrdinaryFamily.enrich_base (projection_unique hm) _).trans
    (LocalModels.counit_classifier hm (Over.mk ((classify hm X).symm x)))

def readFamily (x : CrossRatios m X) : Family m X :=
  (realized hm x).charts hm (𝟙 _)

theorem readFamily_eq (x : CrossRatios m X) : (readFamily hm x).value = x := by
  rw [readFamily,Pointed.charts_value,Category.id_comp,realized_base,Equiv.apply_symm_apply]

theorem readFamily_pull (x : CrossRatios m X) (f : Y ⟶ X) :
    ((readFamily hm x).restrict f).Rel (readFamily hm (pull f x)) := by
  apply (Family.eq_iff _ _).mp
  rw [← pull_value,readFamily_eq,readFamily_eq]

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
