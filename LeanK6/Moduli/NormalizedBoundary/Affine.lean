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

public import LeanK6.Moduli.NormalizedBoundary.Gluing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 98000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ}
variable {S T U V : Site}

namespace RelativeSpec

variable {B : Type} [CommRing B] (u : S.unop →+* B)

def obj : Site :=
  letI := (u.comp (algebraMap ℂ S.unop)).toAlgebra
  op (CommAlgCat.of ℂ B)

def projection : obj u ⟶ S :=
  letI := (u.comp (algebraMap ℂ S.unop)).toAlgebra
  let a : S.unop →ₐ[ℂ] B := { u with commutes' _ := rfl }
  (CommAlgCat.ofHom a).op

abbrev Over (x : T ⟶ S) := {g : T ⟶ obj u // g ≫ projection u = x}

def underlying {x : T ⟶ S} (g : Over u x) : B →+* T.unop :=
  g.val.unop.hom.toRingHom

theorem commutes {x : T ⟶ S} (g : Over u x) :
    (underlying u g).comp u = x.unop.hom.toRingHom :=
  congrArg (fun a : T ⟶ S => a.unop.hom.toRingHom) g.property

def lift (x : T ⟶ S) (g : B →+* T.unop) (h : g.comp u = x.unop.hom.toRingHom) : Over u x := by
  letI := (u.comp (algebraMap ℂ S.unop)).toAlgebra
  let a : B →ₐ[ℂ] T.unop := { g with
    commutes' c := (DFunLike.congr_fun h (algebraMap ℂ S.unop c)).trans (x.unop.hom.commutes c) }
  refine ⟨(CommAlgCat.ofHom a).op,?_⟩
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact AlgHom.ext (fun b => DFunLike.congr_fun h b)

theorem ext {x : T ⟶ S} {g h : Over u x} (e : underlying u g = underlying u h) : g = h :=
  Subtype.ext (Quiver.Hom.unop_inj (CommAlgCat.hom_ext
    (AlgHom.ext fun b => DFunLike.congr_fun e b)))

def pull {x : T ⟶ S} (g : Over u x) (f : U ⟶ T) : Over u (f ≫ x) :=
  ⟨f ≫ g.val,by rw [Category.assoc,g.property]⟩

end RelativeSpec

def chartRing (m r : ℕ) (i : TreeIndex m) :
    (charts m r i).unop →+* Normalized (Slice.seamIdeal (tree i) r) :=
  Normalization.restrict _

def affine (m r : ℕ) (i : TreeIndex m) : Site := RelativeSpec.obj (chartRing m r i)

def projection (m r : ℕ) (i : TreeIndex m) : affine m r i ⟶ charts m r i :=
  RelativeSpec.projection (chartRing m r i)

abbrev OverChart (x : Local m r S) :=
  {g : S ⟶ affine m r x.index // g ≫ projection m r x.index = x.point}

theorem read_eval (x : Local m r S) : (read x).eval = x.point.unop.hom := by
  rw [read,Slice.eval_push,Slice.eval_universal]
  rfl

def affineLifts (x : Local m r S) : OverChart x ≃ Slice.Lifts (read x) where
  toFun g := ⟨RelativeSpec.underlying (chartRing m r x.index) (x:=x.point) g,
    (RelativeSpec.commutes (chartRing m r x.index) (x:=x.point) g).trans
      (congrArg AlgHom.toRingHom (read_eval x).symm)⟩
  invFun p := RelativeSpec.lift (chartRing m r x.index) x.point p.val
    (p.property.trans (congrArg AlgHom.toRingHom (read_eval x)))
  left_inv _ := RelativeSpec.ext (chartRing m r x.index) (x:=x.point) rfl
  right_inv _ := Slice.Lifts.ext_val rfl

variable [Fact (2 ≤ m)]

def affinePoints (x : Local m r S) :
    OverChart x ≃ Fiber (Section.single (A:=roots m r) x) :=
  (affineLifts x).trans (singleChart x).symm

def pullOver {x : Local m r S} (g : OverChart x) (f : T ⟶ S) : OverChart (x.pull f) :=
  RelativeSpec.pull (chartRing m r x.index) (x:=x.point) g f

theorem affinePoints_pull (x : Local m r S) (g : OverChart x) (f : T ⟶ S) :
    affinePoints (x.pull f) (pullOver g f) = (affinePoints x g).pull f := by
  apply (singleChart (x.pull f)).injective
  rw [singleChart_pull,affinePoints,affinePoints,Equiv.trans_apply,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact Slice.Lifts.ext_val rfl

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
