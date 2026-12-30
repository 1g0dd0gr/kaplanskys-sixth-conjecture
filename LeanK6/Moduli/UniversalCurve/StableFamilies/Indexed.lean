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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Rational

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


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

variable [IsAlgClosed K]

def indexed : Data.Curve d ≃ Rational.Point (π hm d) :=
  (geometricFiber d).trans (FamilyOf.points (X:=spec K) hm d (𝟙 (spec K))).symm

theorem indexed_apply (u : Data.Curve d) :
    (indexed hm d u).val = FamilyOf.raw (X:=spec K) hm d (𝟙 (spec K)) u := rfl

theorem indexed_component (w : PLine K) :
    (indexed hm d (component d (RingHom.id K) V w)).val =
      constant w ≫ branch hm d V := by
  rw [indexed_apply]
  exact (branch_point hm d V (𝟙 (spec K)) w).symm

theorem indexed_mark (i : Option (Fin m)) :
    (indexed hm d (sectionAt d (RingHom.id K) i)).val =
      FamilyOf.mark (X:=spec K) hm d i := by
  rw [indexed_apply]
  exact (FamilyOf.raw_mark (X:=spec K) hm d (𝟙 (spec K)) i).trans (by
    rw [send,CategoryTheory.Functor.map_id,Category.id_comp])

theorem indexed_node (N : Edge d) :
    (indexed hm d (junction d (RingHom.id K) N)).val = node hm d N :=
  indexed_component hm d N.val PLine.infinity

theorem through_branch (u : Rational.Point (π hm d)) :
    ∃ (W : Vtx d) (w : PLine K), u.val = constant w ≫ branch hm d W := by
  obtain ⟨p,rfl⟩ := (indexed hm d).surjective u
  obtain ⟨W,w,rfl⟩ := Components.cover d hm p
  exact ⟨W,w,indexed_component hm d W w⟩

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
