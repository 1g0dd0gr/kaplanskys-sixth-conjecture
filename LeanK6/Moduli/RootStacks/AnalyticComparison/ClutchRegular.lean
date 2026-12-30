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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchInput

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

open Bundled SiteCover

variable {K : Type} [CommRing K] [Algebra ℂ K]

def specialize {x : (domain t s r).Pt K} {z : (Bundle.objects n r).Pt K}
    (p : Isom J x z) (φ : K →ₐ[ℂ] ℂ) : Isom J (Affine.push φ x) (Affine.push φ z) :=
  ((Etale.base n r).pull φ).map p

theorem coefficient_along {x : (domain t s r).Pt K} {z : (Bundle.objects n r).Pt K}
    (p : Isom J x z) (φ : K →ₐ[ℂ] ℂ)
    {x' : (domain t s r).C} {z' : (Bundle.objects n r).C} (q : Isom J x' z')
    (hx : Affine.push φ x = x') (hz : Affine.push φ z = z')
    (h : ((Etale.base n r).pull φ).map p ≫ (inputs J r).along φ x x' hx =
      (atlasFamily n r).along φ z z' hz ≫ q) (k : Moduli.Index n) :
    coefficient J (specialize J p φ) k = coefficient J q k := by
  apply coefficient_congr J _ _ hx hz
  rw [Algebraic.Fibered.Family.along,Algebraic.Fibered.Family.along,inputs_base] at h
  change specialize J p φ ≫ 𝟙 _ ≫ eqToHom (congrArg (inputs J r).obj hx) =
    (𝟙 _ ≫ eqToHom (congrArg (atlasFamily n r).obj hz)) ≫ q at h
  rw [Category.id_comp,Category.id_comp] at h
  exact h

theorem coefficient_regular {x : (domain t s r).Pt K} {z : (Bundle.objects n r).Pt K}
    (p : Isom J x z) (k : Moduli.Index n) :
    ∃ b : K, ∀ φ : K →ₐ[ℂ] ℂ, φ b = coefficient J (specialize J p φ) k := by
  let S := op (CommAlgCat.of ℂ K)
  obtain ⟨b,hb⟩ := global_factor J (x:=Affine.left x) (y:=Affine.right x) (z:=z) (S:=S) p k
  refine ⟨b.val,fun φ => ?_⟩
  let f : complexPoint ⟶ S := (CommAlgCat.ofHom φ).op
  have h := etale_le_pointTopology _ (common_cover J (S:=S)
    (x:=Affine.left x) (y:=Affine.right x) (z:=z)) f
  exact congrArg Units.val (hb f h)

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
