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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.PieceExt
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Projected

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

theorem geometric_ext [AlgebraicGeometry.IsReduced A.left] {f g : A ⟶ B}
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K] (t : space (spec K) ⟶ A),
      t ≫ f = t ≫ g) : f = g := by
  apply over_ext
  apply ClosedCover.LocallyEqual.ext
  intro a
  obtain ⟨K,_,_,_,t,e⟩ := geometric_lift (A:=A) a
  exact ⟨_,t.left,⟨_,e⟩,congrArg (fun m : space (spec K) ⟶ B => m.left) (h K t)⟩

variable {m : ℕ} (hm : 2 ≤ m) {p : A ⟶ B} (x : B ⟶ M m) (f : A ⟶ C m)
variable (u : IsPullback p f x (Models.projection hm))

include u in
theorem model_at (t : space X ⟶ B) (d : Data m X.unop) (w : t ≫ x = FamilyOf.base hm d) :
    ∃ j : FamilyOf.curve hm d ⟶ A, IsPullback j (FamilyOf.π hm d) p t ∧
      j ≫ f = FamilyOf.total hm d := by
  obtain ⟨j,b,c⟩ := u.exists_lift (FamilyOf.π hm d ≫ t) (FamilyOf.total hm d)
    (by rw [Category.assoc,w];exact Pull.square _ _)
  refine ⟨j,?_,c⟩
  apply IsPullback.flip
  refine IsPullback.of_bot ?_ b.symm u
  rw [w,c]
  exact IsPullback.of_hasPullback _ _

include hm in
theorem model_open (T : Tree m) (b : B.left) (k : x.left b ∈ Set.range (baseChart T).left) :
    ∃ (X : Site) (t : space X ⟶ B) (d : Data m X.unop),
      IsOpenImmersion t.left ∧ b ∈ Set.range t.left ∧ d.Fits T ∧ t ≫ x = FamilyOf.base hm d := by
  have := base_open T
  let W : B.left.Opens := x.left ⁻¹ᵁ ⟨_,(baseChart T).left.isOpenMap.isOpen_range⟩
  obtain ⟨R,v,o,r,l⟩ := Scheme.exists_affine_mem_range_and_range_subset (show b ∈ W from k)
  let X := asSite (A:=B) v
  let t : space X ⟶ B := overSite v
  obtain ⟨w,e⟩ := factor_open (baseChart T) (t ≫ x) (by
    rintro _ ⟨y,rfl⟩
    exact l ⟨y,rfl⟩)
  obtain ⟨g,rfl⟩ := send_surjective w
  refine ⟨X,t,(raw T).push g.unop.hom.toRingHom,o,r,(fits T).push _,?_⟩
  apply (classify hm X).injective
  rw [← e,classify_baseChart,FamilyOf.base,Equiv.apply_symm_apply]
  rfl

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
