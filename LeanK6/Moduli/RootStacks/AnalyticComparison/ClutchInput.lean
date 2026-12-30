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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchScale
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Cover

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

abbrev pairMap (r : ℕ) [NeZero r] :=
  (rootStack t r).pairMap (rootStack s r) (rootStack n r) (rule J r).morphism

abbrev domain (t s r : ℕ) := (Bundle.objects t r).prod (Bundle.objects s r)

abbrev inputs (r : ℕ) [NeZero r] : Algebraic.Fibered.Family (Etale.base n r) (domain t s r) :=
  (pairMap J r).pair (atlasFamily t r) (atlasFamily s r)

abbrev Isom {K : Type} [CommRing K] [Algebra ℂ K]
    (x : (domain t s r).Pt K) (z : (Bundle.objects n r).Pt K) :=
  (atlasFamily n r).obj z ⟶ (inputs J r).obj x

variable {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

theorem inputs_base (φ : K →ₐ[ℂ] L) (x : (domain t s r).Pt K) :
    (inputs J r).base φ x = 𝟙 _ := by
  let f := (pairMap J r).map L
  let u := ((atlasFamily t r).obj (Affine.left (Affine.push φ x)),
    (atlasFamily s r).obj (Affine.right (Affine.push φ x)))
  change 𝟙 _ ≫ f.map (𝟙 u) = _
  rw [f.map_id,Category.id_comp]
  rfl

def coefficient {x : (domain t s r).C} {z : (Bundle.objects n r).C} (p : Isom J x z)
    (k : Moduli.Index n) : ℂ :=
  factor (S:=complexPoint) J (x:=Affine.left x) (y:=Affine.right x) (z:=z) p k (𝟙 _)
    (etale_le_pointTopology _ (common_cover (S:=complexPoint) J
      (x:=Affine.left x) (y:=Affine.right x) (z:=z)) _)

theorem coefficient_congr {x x' : (domain t s r).C} {z z' : (Bundle.objects n r).C}
    (p : Isom J x z) (q : Isom J x' z')
    (hx : x = x') (hz : z = z')
    (h : p ≫ eqToHom (congrArg (inputs J r).obj hx) =
      eqToHom (congrArg (atlasFamily n r).obj hz) ≫ q) (k : Moduli.Index n) :
    coefficient J p k = coefficient J q k := by
  subst x' z'
  rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp] at h
  rw [h]

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
