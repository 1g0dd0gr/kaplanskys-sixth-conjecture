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

public import LeanK6.Moduli.UniversalCurve.Components.TreeIsomorphism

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

open ProjectiveLine Components
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}
variable (G : RationalTree hm p s)

namespace RationalTree

open Geometry

theorem inside (u : line (spec K) ⟶ A) :
    ∃ V, Set.range u.left ⊆ Set.range (G.piece V) := by
  have h : IsIrreducible (Set.range u.left) := by
    rw [← Set.image_univ]
    exact (irreducible_line K).image u.left u.left.continuous.continuousOn
  let t := (univ : Finset G.tree.Vertex).image fun V => Set.range (G.piece V)
  have o : ∀ z ∈ t, IsClosed z := by
    intro z hz
    obtain ⟨V,_,rfl⟩ := mem_image.mp hz
    have : IsClosedImmersion (G.piece V) := G.closed V
    exact (G.piece V).isClosedEmbedding.isClosed_range
  have c : Set.range u.left ⊆ ⋃₀ (↑t : Set _) := by
    intro y _
    obtain ⟨V,k⟩ := G.cover y
    exact Set.mem_sUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ V),k⟩
  obtain ⟨z,hz,k⟩ := isIrreducible_iff_sUnion_isClosed.mp h t o c
  obtain ⟨V,_,rfl⟩ := mem_image.mp hz
  exact ⟨V,k⟩

theorem distinct [IsAlgClosed K] {V W : G.tree.Vertex}
    (k : Set.range (G.piece V) ⊆ Set.range (G.piece W)) : V = W := by
  by_contra n
  have l (z : PLine K) := k (Set.mem_range_self (f:=G.piece V) (pt z))
  rcases G.neighbors (V:=V) (W:=W) ⟨pt PLine.infinity,rfl⟩ (l PLine.infinity) n with
    ⟨N,rfl,rfl⟩|⟨N,rfl,rfl⟩
  · obtain ⟨w,r⟩ := l (PLine.affine 0)
    obtain ⟨x,a,_⟩ := Scheme.exists_preimage_of_isPullback (G.meet N) _ _ r.symm
    have z : x = IsLocalRing.closedPoint K := Subsingleton.elim (α:=PrimeSpectrum K) _ _
    rw [z] at a
    exact PLine.affine_ne_infty (0 : K) (pt_injective (K:=K) a.symm)
  · obtain ⟨w,r⟩ := l PLine.infinity
    obtain ⟨x,_,a⟩ := Scheme.exists_preimage_of_isPullback (G.meet N) _ _ r
    have z : x = IsLocalRing.closedPoint K := Subsingleton.elim (α:=PrimeSpectrum K) _ _
    rw [z] at a
    exact PLine.affine_ne_infty _ (pt_injective (K:=K) a)

theorem onto_branch [IsAlgClosed K] (u : line (spec K) ⟶ A) :
    ∃ (V : G.tree.Vertex) (g : line (spec K) ⟶ line (spec K)), g ≫ G.branch V = u := by
  obtain ⟨V,h⟩ := G.inside u
  have : IsClosedImmersion (G.piece V) := G.closed V
  let f := pullback.fst u.left (G.piece V)
  let r := pullback.snd u.left (G.piece V)
  have : Surjective f := by
    constructor
    intro x
    obtain ⟨y,e⟩ := h ⟨x,rfl⟩
    obtain ⟨z,l,_⟩ := Scheme.Pullback.exists_preimage_pullback x y e.symm
    exact ⟨z,l⟩
  have : AlgebraicGeometry.IsReduced (line (spec K)).left := Geometry.reduced le_rfl (standard K)
  have : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  have l : (inv f ≫ r) ≫ G.piece V = u.left := by
    rw [Category.assoc,show r ≫ G.piece V = f ≫ u.left from pullback.condition.symm,IsIso.inv_hom_id_assoc]
  refine ⟨V,Over.homMk (inv f ≫ r) ?_,over_ext l⟩
  rw [← Over.w (G.branch V),← Category.assoc,l,Over.w,Over.w]

theorem cancel {f g : B ⟶ line (spec K)} (V : G.tree.Vertex)
    (h : f ≫ G.branch V = g ≫ G.branch V) : f = g := by
  have := G.closed V
  exact over_ext ((cancel_mono (G.branch V).left).mp
    (congrArg (fun z : B ⟶ A => z.left) h))

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
