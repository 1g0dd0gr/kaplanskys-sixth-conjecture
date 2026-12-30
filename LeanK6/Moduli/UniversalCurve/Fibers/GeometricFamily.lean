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

public import LeanK6.Moduli.UniversalCurve.Fibers.ChangeTree
public import LeanK6.Moduli.UniversalCurve.Fibers.GeometricTotal
public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedTests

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
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]

include u k in
theorem model_geom (t : space (spec K) ⟶ B) :
    ∃ (d : Data m K) (e : Geometry.curve hm d ≅ source p t),
      e.hom ≫ toBase p t = Geometry.π hm d ∧
      (∀ i, FamilyOf.mark (X:=spec K) hm d i ≫ e.hom = mark sec t i) ∧
      e.hom ≫ original p t ≫ f = FamilyOf.total (X:=spec K) hm d := by
  obtain ⟨d,r⟩ := trivialize (classify hm (spec K) (t ≫ x))
  have a : t ≫ x = FamilyOf.base (X:=spec K) hm d := by
    rw [FamilyOf.base,r,Equiv.symm_apply_apply]
  obtain ⟨j,e,c⟩ := model_at (X:=spec K) hm x f u t d a
  refine ⟨d,e.isoPullback,e.isoPullback_hom_snd,
    agree_fiber (X:=spec K) hm sec x f u k d a j e c,?_⟩
  rw [← Category.assoc,show e.isoPullback.hom ≫ original p t = j from e.isoPullback_hom_fst,c]

variable (x' : B ⟶ M m) (f' : A ⟶ C m)
variable (u' : IsPullback p f' x' (Models.projection hm))
variable (k' : ∀ i, s i ≫ f' = x' ≫ Models.marking hm i)

include u k u' k' sec in
theorem total_geom (t : space (spec K) ⟶ B) : original p t ≫ f = original p t ≫ f' := by
  obtain ⟨d,e,b,q,c⟩ := model_geom hm sec x f u k t
  obtain ⟨d',e',b',q',c'⟩ := model_geom hm sec x' f' u' k' t
  let z := e ≪≫ e'.symm
  have l : z.hom ≫ e'.hom = e.hom := by
    rw [show z.hom = e.hom ≫ e'.inv from rfl,Category.assoc,e'.inv_hom_id,Category.comp_id]
  have h : z.hom ≫ Geometry.π hm d' = Geometry.π hm d := by
    rw [← b',← Category.assoc,l,b]
  have j (i) : FamilyOf.mark (X:=spec K) hm d i ≫ z.hom =
      FamilyOf.mark (X:=spec K) hm d' i := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc,l,q,q']
  apply (cancel_epi e.hom).mp
  rw [c,← l,Category.assoc,c',geom_total hm d d' z h j]

end Change

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
