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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {S T U X Y Z : Scheme.{u}}

variable (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (e : f ≫ q = p) (t : T ⟶ S) (v : U ⟶ T)

def restrict : pullback p (v ≫ t) ⟶ pullback p t :=
  pullback.map _ _ _ _ (𝟙 _) v (𝟙 _) (by simp) (by simp)

@[reassoc]
theorem restrict_fst : restrict p t v ≫ pullback.fst p t = pullback.fst p (v ≫ t) := by
  simp [restrict]

@[reassoc]
theorem restrict_snd : restrict p t v ≫ pullback.snd p t = pullback.snd p (v ≫ t) ≫ v := by
  simp [restrict]

theorem restrict_square :
    IsPullback (restrict p t v) (pullback.snd _ _) (pullback.snd _ _) v := by
  refine IsPullback.of_right ?_ (restrict_snd p t v) (IsPullback.of_hasPullback p t)
  rw [restrict_fst]
  exact IsPullback.of_hasPullback _ _

theorem descent_square :
    IsPullback (baseChange p q f e (v ≫ t)) (restrict p t v) (restrict q t v)
      (baseChange p q f e t) := by
  refine IsPullback.of_right ?_ ?_ (restrict_square q t v).flip
  · rw [baseChange_snd,baseChange_snd]
    exact (restrict_square p t v).flip
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,restrict_fst,baseChange_fst,baseChange_fst,
      restrict_fst_assoc]
  rw [Category.assoc,Category.assoc,restrict_snd,baseChange_snd,baseChange_snd_assoc,restrict_snd]

theorem descend [Surjective v] [Flat v] [QuasiCompact v]
    (h : IsIso (baseChange p q f e (v ≫ t))) : IsIso (baseChange p q f e t) := by
  refine MorphismProperty.of_isPullback_of_descendsAlong
    (P:=MorphismProperty.isomorphisms Scheme) (Q:=@Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (descent_square p q f e t v) ?_ h
  exact MorphismProperty.of_isPullback (restrict_square q t v).flip
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩

end LeanK6.Divisibility.RootRatios.CompareFiber
end
