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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineReading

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

variable [IsAlgClosed K] (hm : 2 ≤ m)
variable (d : Data m K) (e : C.comparison.base t = global (S:=spec K) d)
variable (h : L.Splits C)

open Geometry Classification
include hm e h

omit e h in
theorem constant_on {V : Vtx d} {E : Distance m}
    (f : (Change.source p t).left ⟶ (Geometry.curve hm d).left)
    (k : Set.range ((L.map E).left ≫ f) ⊆ locus hm d V)
    (y : PLine K) (r : ∀ z, (screen hm d V).left (f ((L.map E).left (pt z))) = pt y)
    (u : ∀ z, (FamilyOf.projectTo (X:=spec K) hm d E.ne).left (f ((L.map E).left (pt z))) =
      pt z) : False := by
  have q (z : PLine K) : (branch hm d V).left (pt y) = f ((L.map E).left (pt z)) :=
    (congrArg (branch hm d V).left (r z).symm).trans (retract hm d V (k ⟨pt z,rfl⟩))
  have v (z : PLine K) :
      (FamilyOf.projectTo (X:=spec K) hm d E.ne).left ((branch hm d V).left (pt y)) = pt z :=
    (congrArg (FamilyOf.projectTo (X:=spec K) hm d E.ne).left (q z)).trans (u z)
  exact PLine.affine_ne_infty (0 : K) (pt_injective (K:=K)
    ((v (PLine.affine 0)).symm.trans (v PLine.infinity)))

theorem assigned (E : Distance m) :
    ∃ V, Set.range (L.map E).left ⊆ Set.range (L.map (anchor d V)).left := by
  let f := C.comparison.onChange hm t d e
  obtain ⟨V,k⟩ := image_in_branch hm d ((L.map E).left ≫ f.left)
  refine ⟨V,?_⟩
  by_contra n
  obtain ⟨y,u⟩ := h.2 (anchor d V) E n
  have r (z : PLine K) : (screen hm d V).left (f.left ((L.map E).left (pt z))) = pt y :=
    L.evaluated C hm d e E z (anchor d V) y (u z)
  exact L.constant_on hm d (V:=V) (E:=E) f.left k y r (fun z =>
    L.evaluated C hm d e E z E z (h.1 E z))

def selected : PresentedFiber p t d where
  connected := L.connected
  reduced := L.reduced
  lines := {
    map V := (L.map (anchor d V)).left
    base V := congrArg (fun q : ProjectiveLine.line (spec K) ⟶ space (spec K) => q.left)
      (L.base (anchor d V))
    cover x := by
      obtain ⟨E,t⟩ := L.cover x
      obtain ⟨V,v⟩ := L.assigned C hm d e h E
      exact ⟨V,v t⟩ }

theorem selected_point (V : Vtx d) (z : PLine K) :
    (L.selected C hm d e h).point V z = L.point (anchor d V) z := over_ext rfl

theorem presentation :
    ∃ D : PresentedFiber p t d, Spans C D := by
  refine ⟨L.selected C hm d e h,?_⟩
  intro V z
  rw [selected_point]
  exact h.1 (anchor d V) z

end TestLines

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
