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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.TransportTree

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

variable {m : ℕ} (hm : 2 ≤ m) {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable (sec : ∀ i, s i ≫ p = 𝟙 B)
variable (x : B ⟶ M m) (f : A ⟶ C m)
variable (u : IsPullback p f x (Models.projection hm))
variable (k : ∀ i, s i ≫ f = x ≫ Models.marking hm i)

namespace Change

def mark (t : space X ⟶ B) (i : Option (Fin m)) : space X ⟶ Change.source p t :=
  pullback.lift (t ≫ s i) (𝟙 _) (by rw [Category.id_comp,Category.assoc,sec,Category.comp_id])

theorem mark_total (t : space X ⟶ B) (i : Option (Fin m)) :
    mark sec t i ≫ original p t = t ≫ s i := pullback.lift_fst _ _ _

theorem mark_base (t : space X ⟶ B) (i : Option (Fin m)) :
    mark sec t i ≫ toBase p t = 𝟙 _ := pullback.lift_snd _ _ _

variable {t : space X ⟶ B} (d : Data m X.unop) (a : t ≫ x = FamilyOf.base hm d)
variable (j : FamilyOf.curve hm d ⟶ A)
variable (e : IsPullback j (FamilyOf.π hm d) p t)
variable (h : j ≫ f = FamilyOf.total hm d)

include a h k u sec e in
theorem agree (i : Option (Fin m)) : FamilyOf.mark hm d i ≫ j = t ≫ s i := by
  apply u.hom_ext
  · rw [Category.assoc,e.w,← Category.assoc]
    rw [show FamilyOf.mark hm d i ≫ FamilyOf.π hm d = 𝟙 _ from Pull.mark_base _ _ _,
      Category.id_comp,Category.assoc,sec,Category.comp_id]
  · rw [Category.assoc,h,Category.assoc t,k,← Category.assoc t,a]
    exact Pull.mark_total _ _ _

include a h k u in
theorem agree_fiber (i : Option (Fin m)) :
    FamilyOf.mark hm d i ≫ e.isoPullback.hom = mark sec t i := by
  apply pullback.hom_ext
  · rw [Category.assoc,e.isoPullback_hom_fst]
    exact (agree hm sec x f u k d a j e h i).trans (mark_total sec t i).symm
  · rw [Category.assoc,e.isoPullback_hom_snd]
    exact (Pull.mark_base hm (FamilyOf.base hm d) i).trans (mark_base sec t i).symm

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra ℂ K]
include k u in
theorem tree (t : space (spec K) ⟶ B) :
    Nonempty (RationalTree hm (toBase p t) (mark sec t)) := by
  obtain ⟨d,r⟩ := trivialize (classify hm (spec K) (t ≫ x))
  have a : t ≫ x = FamilyOf.base (X:=spec K) hm d := by
    rw [FamilyOf.base,r,Equiv.symm_apply_apply]
  obtain ⟨j,b,c⟩ := u.exists_lift (Geometry.π hm d ≫ t) (FamilyOf.total (X:=spec K) hm d)
    (by rw [Category.assoc,a];exact Pull.square _ _)
  have e : IsPullback j (Geometry.π hm d) p t := by
    apply IsPullback.flip
    refine IsPullback.of_bot ?_ b.symm u
    rw [a,c]
    exact IsPullback.of_hasPullback _ _
  exact ⟨(Geometry.canonicalTree hm d).move e.isoPullback e.isoPullback_hom_snd
    (agree_fiber (X:=spec K) hm sec x f u k d a j e c)⟩

end Change

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
