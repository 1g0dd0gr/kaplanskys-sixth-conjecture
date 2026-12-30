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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClosedNeighborhood
public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClosedPair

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

variable {k l : I} {D : P.Opens} {E : Q.Opens}
variable (v : Valid i f k l D E)

def Valid.map (j : I) : Limits.pullback D.ι (i j) ⟶ E.toScheme :=
  IsOpenImmersion.lift E.ι _ (v.lands j)

theorem Valid.comp (j : I) : v.map j ≫ E.ι = pullback.snd D.ι (i j) ≫ f j :=
  IsOpenImmersion.lift_fac _ _ _

theorem Valid.compatible (a : Agree i f) :
    pullback.fst (pullback.fst D.ι (i k)) (pullback.fst D.ι (i l)) ≫ v.map k =
      pullback.snd _ _ ≫ v.map l := by
  apply (cancel_mono E.ι).mp
  rw [Category.assoc,Category.assoc,Valid.comp,Valid.comp,← Category.assoc,← Category.assoc]
  apply a
  rw [Category.assoc,Category.assoc,← pullback.condition,← pullback.condition,← Category.assoc,
    pullback.condition,Category.assoc]

theorem Valid.satisfied (j : I) {g : D.toScheme ⟶ E.toScheme}
    (e : pullback.fst D.ι (i j) ≫ g = v.map j) {Z : Scheme.{0}}
    (a : Z ⟶ D.toScheme) (b : Z ⟶ L) (h : a ≫ D.ι = b ≫ i j) :
    a ≫ g ≫ E.ι = b ≫ f j := by
  let c := pullback.lift a b h
  have r : a ≫ g = c ≫ v.map j := by
    rw [← e,← Category.assoc,show c ≫ pullback.fst _ _ = a from pullback.lift_fst _ _ _]
  rw [← Category.assoc,r,Category.assoc,Valid.comp,← Category.assoc,
    show c ≫ pullback.snd _ _ = b from pullback.lift_snd _ _ _]

include v in
theorem Valid.affine [AlgebraicGeometry.IsReduced P] (d : IsAffineOpen D) (z : IsAffineOpen E)
    (h : Pieces i) (a : Agree i f) : ∃ g : D.toScheme ⟶ Q, Realizes i f D.ι g := by
  have := h.closed k
  have := h.closed l
  have : IsAffine D.toScheme := d
  have : IsAffine E.toScheme := z
  have : AlgebraicGeometry.IsReduced D.toScheme := isReduced_of_isOpenImmersion D.ι
  obtain ⟨g,b,c⟩ := closedPair (pullback.fst D.ι (i k)) (pullback.fst D.ι (i l))
    (v.map k) (v.map l) (v.cover h) (v.compatible a)
  refine ⟨g ≫ E.ι,?_⟩
  intro j Z r s t
  rcases isEmpty_or_nonempty Z with emp | nex
  · exact isInitialOfIsEmpty.hom_ext _ _
  let w : Z := Classical.choice nex
  have rD : i j (s w) ∈ D := by
    rw [← Scheme.Hom.comp_apply,← t]; exact (r w).property
  rcases (v j _ rD).1 with rfl|rfl
  · exact v.satisfied j b r s t
  · exact v.satisfied j c r s t

end ClosedCover

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
