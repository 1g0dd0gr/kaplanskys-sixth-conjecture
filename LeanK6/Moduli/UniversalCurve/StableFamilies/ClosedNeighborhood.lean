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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClosedPieces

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

def Valid (i : I → (L ⟶ P)) (f : I → (L ⟶ Q)) (k l : I) (U : P.Opens) (V : Q.Opens) : Prop :=
  ∀ j (z : L), i j z ∈ U → (j = k ∨ j = l) ∧ f j z ∈ V

theorem Pieces.neighborhood [Finite I] (h : Pieces i) (u : Agree i f) (x : P) :
    ∃ (U : P.Opens) (V : Q.Opens) (k l : I), IsAffineOpen U ∧ IsAffineOpen V ∧ x ∈ U ∧
      Valid i f k l U V := by
  obtain ⟨k,l,b⟩ := h.double x
  obtain ⟨o,z,rfl⟩ := h.cover x
  obtain ⟨V,v,m,_⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f o z))
  let F (j : I) : Set L := {a | ¬ ((j = k ∨ j = l) ∧ f j a ∈ V)}
  have closed (j : I) : IsClosed (i j '' F j) := by
    have := h.closed j
    apply (i j).isClosedEmbedding.isClosedMap
    by_cases e : j = k ∨ j = l
    · simp only [F,e,true_and]
      exact (V.isOpen.preimage (f j).continuous).isClosed_compl
    · simp [F,e]
  let W : P.Opens := ⟨(⋃ j, i j '' F j)ᶜ,(isClosed_iUnion_of_finite closed).isOpen_compl⟩
  have w : i o z ∈ W := by
    intro n
    obtain ⟨j,y,t,e⟩ := Set.mem_iUnion.mp n
    exact t ⟨b j ⟨y,e⟩,by rw [u.points j o y z e];exact m⟩
  obtain ⟨U,a,r,c⟩ := exists_isAffineOpen_mem_and_subset w
  refine ⟨U,V,k,l,a,v,r,?_⟩
  intro j y g
  by_contra n
  exact c g (Set.mem_iUnion.mpr ⟨j,y,n,rfl⟩)

variable {k l : I} {D : P.Opens} {E : Q.Opens}
variable (v : Valid i f k l D E)
include v

theorem Valid.lands (j : I) :
    Set.range (pullback.snd D.ι (i j) ≫ f j) ⊆ Set.range E.ι := by
  rintro _ ⟨z,rfl⟩
  have t : i j (pullback.snd D.ι (i j) z) ∈ D := by
    rw [← Scheme.Hom.comp_apply,← pullback.condition]
    exact (pullback.fst D.ι (i j) z).property
  exact ⟨⟨_,(v j _ t).2⟩,rfl⟩

theorem Valid.cover (h : Pieces i) (x : D.toScheme) :
    x ∈ Set.range (pullback.fst D.ι (i k)) ∨ x ∈ Set.range (pullback.fst D.ι (i l)) := by
  obtain ⟨j,y,e⟩ := h.cover (D.ι x)
  obtain ⟨z,r,_⟩ := Scheme.Pullback.exists_preimage_pullback x y e.symm
  rcases (v j y (e.symm ▸ x.property)).1 with rfl|rfl
  · exact .inl ⟨z,r⟩
  · exact .inr ⟨z,r⟩

end ClosedCover

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
