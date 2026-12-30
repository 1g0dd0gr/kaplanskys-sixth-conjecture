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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RecoveredFamily
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionComponents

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

namespace Classification

open Contraction Components

variable {m : ℕ} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable (C : Contraction.System p s) (hm : 2 ≤ m)
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable {t : space (spec K) ⟶ B} {d : Data m K} (D : PresentedFiber p t d)

def anchor (d : Data m K) (V : Vtx d) : Distance m :=
  ⟨first V,second V,(anchors V).ne⟩

def Spans : Prop :=
  ∀ (V : Vtx d) (z : PLine K),
    ∃ (x : Contraction.Axis K (anchor d V)) (w : Homogeneous K),
      C.allows (D.point V z) x w ∧ PLine.mk w = z

theorem selected (u : space (spec K) ⟶ A) : Nonempty (C.Selection u) := by
  have k : Nonempty (C.Selection (send (𝟙 _) ≫ u)) :=
    geometric_cover K _ (C.cover u) (𝟙 _)
  rw [send,CategoryTheory.Functor.map_id,Category.id_comp] at k
  exact k

theorem characterization (e : C.comparison.base t = global (S:=spec K) d) :
    Spans C D ↔ D.Reads C.comparison := by
  constructor
  · intro h V z
    obtain ⟨a⟩ := selected C (D.point V z)
    obtain ⟨w,t,k⟩ := a.evaluation (d:=d) (by rw [D.over,e])
    obtain ⟨x,b,l,r⟩ := h V z
    exact ⟨w,t,(k (anchor d V)).trans ((PLine.eq.mpr
      (C.linked (a.ok (anchor d V)) l).unique).trans r)⟩
  · intro h V z
    obtain ⟨a⟩ := selected C (D.point V z)
    obtain ⟨w,k,r⟩ := h V z
    exact ⟨_,_,a.ok (anchor d V),(a.eval_of_moving w k (anchor d V)).symm.trans r⟩

def Admissible : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra ℂ K] (t : space (spec K) ⟶ B),
    ∃ (d : Data m K), C.comparison.base t = global (S:=spec K) d ∧
      ∃ D : PresentedFiber p t d, Spans C D

theorem criterion : Admissible C ↔ C.comparison.Recognized := by
  constructor
  · intro h K _ _ _ v
    obtain ⟨d,e,L,k⟩ := h K v
    exact ⟨d,e,L,(characterization C L e).mp k⟩
  · intro h K _ _ _ v
    obtain ⟨d,e,L,k⟩ := h K v
    exact ⟨d,e,L,(characterization C L e).mpr k⟩

end Classification

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
