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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleImages
public import LeanK6.Moduli.Stacks.StacksOverSchemes.RepresentableArrows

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

namespace Bundled
variable {m r : ℕ}

variable [Fact (2 ≤ m)] [NeZero r] {x y : (Bundle.objects m r).Pt S.unop}

def equivalence (x y : (Bundle.objects m r).Pt S.unop) :
    (lift (S:=S) x ⟶ lift y) ≃ {a : (Bundle.arrows m r).Pt S.unop //
      (Bundle.source m r).app a = x ∧ (Bundle.target m r).app a = y} where
  toFun p := ⟨image p,image_source p,image_target p⟩
  invFun a := (image_exists a.val a.property.1 a.property.2).choose
  left_inv p := image_injective (image_exists (image p) (image_source p) (image_target p)).choose_spec
  right_inv a := Subtype.ext (image_exists a.val a.property.1 a.property.2).choose_spec

theorem equivalence_natural (p : lift (S:=S) x ⟶ lift y) (f : T ⟶ S) :
    Affine.push f.unop.hom (equivalence x y p).val =
      (equivalence (S:=T) (Affine.push f.unop.hom x) (Affine.push f.unop.hom y)
        (inv (𝟙 _) ≫ p.restrict f ≫ 𝟙 _)).val := by
  rw [IsIso.inv_id,Category.id_comp,Category.comp_id]
  exact image_pull p f

def diagonal (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Diagonal (Etale.base m r) where
  U := Bundle.objects m r
  R := Bundle.arrows m r
  a := atlasFamily m r
  s := Bundle.source m r
  t := Bundle.target m r
  equiv {K} _ _ {x y} := equivalence (S:=op (CommAlgCat.of ℂ K)) x y
  natural {K L} _ _ _ _ f {x y} p :=
    equivalence_natural (S:=op (CommAlgCat.of ℂ K)) (T:=op (CommAlgCat.of ℂ L))
      (x:=x) (y:=y) p (CommAlgCat.ofHom f).op

theorem local_chart (S : Site) (x : (Etale.base m r).fiber S.unop) :
    ∃ R : Sieve S, R ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), R f →
      ∃ z : (diagonal m r).U.Pt T.unop,
      Nonempty ((diagonal m r).a.obj z ⟶ ((Etale.base m r).pull f.unop.hom).obj x) :=
  atlas_local S x

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
