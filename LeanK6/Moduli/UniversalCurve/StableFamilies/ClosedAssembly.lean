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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClosedLocal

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

namespace ClosedCover

variable {P Q L U V W : Scheme.{0}} {I : Type}

variable {i : I → (L ⟶ P)} {f : I → (L ⟶ Q)}

variable [Finite I] [AlgebraicGeometry.IsReduced P]

theorem Pieces.local_map (h : Pieces i) (e : Agree i f) (x : P) :
    ∃ (U : P.Opens), x ∈ U ∧ ∃ g : U.toScheme ⟶ Q, Realizes i f U.ι g := by
  obtain ⟨D,E,k,l,d,v,u,w⟩ := h.neighborhood e x
  exact ⟨D,u,w.affine d v h e⟩

theorem Pieces.descend (h : Pieces i) (e : Agree i f) :
    ∃! g : P ⟶ Q, ∀ k, i k ≫ g = f k := by
  choose U mem g a using h.local_map e
  let c : P.OpenCover := {
    I₀ := P, X x := (U x).toScheme, f x := (U x).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ⟨x,by simpa using mem x⟩, inferInstance⟩ }
  have j (x y : P) : pullback.fst (c.f x) (c.f y) ≫ g x =
      pullback.snd (c.f x) (c.f y) ≫ g y := by
    have : AlgebraicGeometry.IsReduced (c.X x) := isReduced_of_isOpenImmersion (c.f x)
    have : AlgebraicGeometry.IsReduced (Limits.pullback (c.f x) (c.f y)) :=
      isReduced_of_isOpenImmersion (pullback.fst _ _)
    exact h.restrict (a x) (a y) _ _ pullback.condition
  let r := c.glueMorphisms g j
  have l (k : I) : i k ≫ r = f k := by
    apply Scheme.Cover.hom_ext (c.pullback₁ (i k))
    intro x
    change pullback.fst (i k) (c.f x) ≫ i k ≫ r = pullback.fst (i k) (c.f x) ≫ f k
    rw [← Category.assoc,pullback.condition,Category.assoc]
    rw [show c.f x ≫ r = g x from c.ι_glueMorphisms g j x]
    exact a x k _ _ pullback.condition.symm
  exact ⟨r,l,fun q u => h.ext (fun k => (u k).trans (l k).symm)⟩

end ClosedCover

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
