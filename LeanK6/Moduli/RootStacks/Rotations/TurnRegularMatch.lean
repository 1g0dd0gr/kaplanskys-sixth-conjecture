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

public import LeanK6.Moduli.RootStacks.Rotations.TurnRingMatch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 25000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

open RootComparison RootComparison.Etale.Bundled SiteCover
open scoped CategoryTheory.Prod
variable {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

set_option maxHeartbeats 160000 in
theorem triple_base (F : Rule (roots 3 r) (roots 3 r) 3 r) (φ : K →ₐ[ℂ] L) (x : (domain3 r).Pt K) :
    (((rootStack 3 r).pairMap (rootStack 3 r) (rootStack 3 r) F.morphism).pair
      (atlasFamily 3 r) (atlasFamily 3 r)).base φ x = 𝟙 _ := by
  let f := ((rootStack 3 r).pairMap (rootStack 3 r) (rootStack 3 r) F.morphism).map L
  let u := ((atlasFamily 3 r).obj (Affine.push φ (Affine.left x)),
    (atlasFamily 3 r).obj (Affine.push φ (Affine.right x)))
  exact (Category.id_comp (f.map (𝟙 u))).trans (f.map_id u)

theorem input_base (φ : K →ₐ[ℂ] L) (x : (domain3 r).Pt K) :
    (input r).base φ x = 𝟙 _ := triple_base (rule r) φ x

def restrictArrow {x : (domain3 r).Pt K} {z : (Bundle.objects 3 r).Pt K}
    (p : Matching x z) (φ : K →ₐ[ℂ] ℂ) : Matching (Affine.push φ x) (Affine.push φ z) :=
  ((Etale.base 3 r).pull φ).map p

theorem scale_congr {x x' : (domain3 r).C} {z z' : (Bundle.objects 3 r).C}
    (p : Matching x z) (q : Matching x' z') (hx : x = x') (hz : z = z')
    (h : p ≫ eqToHom (congrArg (input r).obj hx) =
      eqToHom (congrArg (atlasFamily 3 r).obj hz) ≫ q) (k : Index 3) :
    (matchArrow p).scale k = (matchArrow q).scale k := by
  subst x' z'
  rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp] at h
  rw [h]

theorem restrict_scale {x : (domain3 r).Pt K} {z : (Bundle.objects 3 r).Pt K}
    (p : Matching x z) (φ : K →ₐ[ℂ] ℂ)
    {x' : (domain3 r).C} {z' : (Bundle.objects 3 r).C} (q : Matching x' z')
    (hx : Affine.push φ x = x') (hz : Affine.push φ z = z')
    (h : ((Etale.base 3 r).pull φ).map p ≫ (input r).along φ x x' hx =
      (atlasFamily 3 r).along φ z z' hz ≫ q) (k : Index 3) :
    (matchArrow (restrictArrow p φ)).scale k = (matchArrow q).scale k := by
  refine scale_congr _ _ hx hz ?_ _
  rw [Algebraic.Fibered.Family.along,Algebraic.Fibered.Family.along,input_base] at h
  change restrictArrow p φ ≫ 𝟙 _ ≫ eqToHom (congrArg (input r).obj hx) =
    (𝟙 _ ≫ eqToHom (congrArg (atlasFamily 3 r).obj hz)) ≫ q at h
  rw [Category.id_comp,Category.id_comp] at h
  exact h

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
