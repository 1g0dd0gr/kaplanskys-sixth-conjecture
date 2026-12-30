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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RecoveredLines
public import LeanK6.Moduli.UniversalCurve.StableFamilies.DegreeOne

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

open Components Change
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {t : space (spec K) ⟶ B}
namespace TestLines
variable (L : TestLines p t m) (C : Contraction.System p s)

variable [IsAlgClosed K] {d : Data m K}
variable (hm : 2 ≤ m) (j : Geometry.curve hm d ⟶ A)
variable (e : IsPullback j (Geometry.π hm d) p t)
variable (h : j ≫ C.comparison.universal hm = FamilyOf.total (X:=spec K) hm d)

include h

theorem reads_placed (E : Distance m) (z : PLine K) (D : Distance m) (y : PLine K)
    (r : Components.eval D.ne (placed d E z) = y) :
    (recovered hm j e).Reads C E z D y := by
  obtain ⟨a⟩ := Classification.selected C ((recovered hm j e).point E z)
  exact ⟨_,_,a.ok D,(a.eval_of_moving (placed d E z)
    (movement C hm j e h E z) D).symm.trans r⟩

theorem splits_of_model : (recovered hm j e).Splits C := by
  constructor
  · intro D z
    exact reads_placed C hm j e h D z D z ((turn d (RingHom.id K) D).apply_symm_apply z)
  intro D E q
  have ne : (median d E).val ≠ (median d D).val :=
    fun v => unequal hm j e D E q (Subtype.ext v)
  by_cases k : (median d E).val ⊆ (median d D).val
  · let y := PLine.affine (Data.Field.screen d D.a D.b (first (median d E)))
    refine ⟨y,fun z => reads_placed C hm j e h E z D y ?_⟩
    exact eval_strict d (RingHom.id K) (median d E) _ D.ne (ssubset_of_subset_of_ne k ne)
  refine ⟨PLine.infinity,fun z => reads_placed C hm j e h E z D PLine.infinity ?_⟩
  exact eval_outside d (RingHom.id K) (median d E) _ D.ne k

end TestLines

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
