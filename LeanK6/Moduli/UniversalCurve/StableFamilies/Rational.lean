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

public import LeanK6.Moduli.UniversalCurve.Components.NodePullback
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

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

namespace Rational

variable {K : Type} [Field K] [Algebra ℂ K] (a : A ⟶ space (spec K))

abbrev Point := Models.At a (𝟙 (spec K))

def overEquiv :
    Point a ≃ {g : (space (spec K)).left ⟶ A.left // g ≫ a.left = 𝟙 _} where
  toFun u := ⟨u.val.left,by
    have e := u.property.trans ((algSpec (CommRingCat.of ℂ)).map_id _)
    exact congrArg (fun b : space (spec K) ⟶ space (spec K) => b.left) e⟩
  invFun g :=
    ⟨Over.homMk g.val (by rw [← Over.w a,← Category.assoc,g.property,Category.id_comp]),by
      rw [send,(algSpec (CommRingCat.of ℂ)).map_id]
      exact over_ext g.property⟩
  left_inv _ := Subtype.ext (over_ext rfl)
  right_inv _ := Subtype.ext rfl

variable [IsAlgClosed K] [LocallyOfFiniteType a.left]

def closed : Point a ≃ closedPoints A.left :=
  (overEquiv a).trans (pointEquivClosedPoint (K:=K) a.left)

theorem closed_apply (u : Point a) :
    (closed a u).val = u.val.left (IsLocalRing.closedPoint K) := rfl

theorem of_closed_locus {s : Set A.left} (h : IsLocallyClosed s)
    (l : ∀ u : Point a, u.val.left (IsLocalRing.closedPoint K) ∉ s) : s = ∅ := by
  have : JacobsonSpace (space (spec K)).left := inferInstanceAs (JacobsonSpace (Spec (CommRingCat.of K)))
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace a.left
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro x hx
  obtain ⟨y,hy,hz⟩ := nonempty_inter_closedPoints (Z:=s) ⟨x,hx⟩ h
  obtain ⟨u,e⟩ := (closed a).surjective ⟨y,hz⟩
  exact l u (show (closed a u).val ∈ s from e.symm ▸ hy)

theorem covers {s : Set A.left} (h : IsLocallyClosed sᶜ)
    (l : ∀ u : Point a, u.val.left (IsLocalRing.closedPoint K) ∈ s) (x : A.left) :
    x ∈ s := by
  have e := of_closed_locus a h (fun u t => t (l u))
  exact Classical.byContradiction (fun k => Set.notMem_empty x (e ▸
    (show x ∈ sᶜ from k)))

end Rational

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
