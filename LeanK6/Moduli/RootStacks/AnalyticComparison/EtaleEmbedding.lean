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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleModel
public import LeanK6.Moduli.RootStacks.Equations.Bundle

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

variable {R : Sieve S} (h : R ∈ etaleTopology S)
include h in
theorem unique_affine {X : Affine} (a b : X.Pt S.unop)
    (e : ∀ {T : Site} (f : T ⟶ S), R f → Affine.push f.unop.hom a = Affine.push f.unop.hom b) :
    a = b := by
  apply Affine.evaluate_injective
  apply unique_algebra h
  intro T f hf
  rw [Affine.comp_evaluate,Affine.comp_evaluate,e f hf]

include h in
theorem glue_affine {X : Affine} (a : ∀ {T : Site} (f : T ⟶ S), R f → X.Pt T.unop)
    (e : ∀ {T V : Site} (f : T ⟶ S) (hf : R f) (g : V ⟶ T),
      Affine.push g.unop.hom (a f hf) = a (g ≫ f) (R.downward_closed hf g)) :
    ∃ x : X.Pt S.unop, ∀ {T : Site} (f : T ⟶ S) (hf : R f), Affine.push f.unop.hom x = a f hf := by
  obtain ⟨w,u⟩ := glue_algebra h (fun f hf => Affine.evaluate (a f hf)) (fun f hf g =>
    (Affine.comp_evaluate _ _).trans (congrArg Affine.evaluate (e f hf g)))
  refine ⟨Affine.push w X.universal,?_⟩
  intro T f hf
  apply Affine.evaluate_injective
  rw [← Affine.comp_evaluate,Affine.evaluate_push_universal,u f hf]

theorem zero_cover [Subsingleton S.unop] : (⊥ : Sieve S) ∈ etaleTopology S := by
  apply covers_etale
  exact fun p hp => (hp.ne_top (Subsingleton.elim _ _)).elim

theorem zero_affine {X : Affine} [Subsingleton S.unop] (a b : X.Pt S.unop) : a = b :=
  unique_affine (S:=S) zero_cover a b (by intro T f h; cases h)

variable {A : Atlas} [A.Prestack]

theorem zero_unique [Subsingleton S.unop] {x y : A.Obj S} (p q : x ⟶ y) : p = q :=
  Atlas.Separated.unique (A:=A) (S:=S) zero_cover p q (by intro T f h; cases h)

def zero_change [Subsingleton S.unop] (x y : A.Obj S) : x ⟶ y :=
  (Atlas.Prestack.glue (A:=A) (S:=S) (x:=x) (y:=y) zero_cover
    ⟨(by intro T f h; cases h),(by intro T U f h; cases h)⟩).choose

def point (x : Local m r S) : (Bundle.Object r x.index).Pt S.unop :=
  Affine.push x.point.unop.hom (Bundle.Object r x.index).universal

theorem point_coordinate (i : TreeIndex m) (x : (Bundle.Object r i).Pt S.unop) :
    point (S:=S) (coordinate i x) = x := Affine.push_evaluate x

theorem coordinate_point (x : Local m r S) : coordinate x.index (point x) = x := by
  rcases x with ⟨i,p⟩
  refine congrArg (Coordinates.mk i) (Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_))
  exact Affine.evaluate_push_universal p.unop.hom

theorem chart_point (x : Local m r S) :
    RootAlgebra.chartPoints (tree x.index) r S.unop (point x) = read x := rfl

def embed (x : Local m r S) : (Bundle.objects m r).Pt S.unop :=
  (Bundle.objIn r x.index).app (point x)

theorem embed_coordinate (i : TreeIndex m) (x : (Bundle.Object r i).Pt S.unop) :
    embed (S:=S) (coordinate i x) = (Bundle.objIn r i).app x := by
  unfold embed
  rw [point_coordinate]
  rfl

theorem embed_pull (x : Local m r S) (f : T ⟶ S) :
    embed (x.pull f) = Affine.push f.unop.hom (embed x) :=
  ((Bundle.objIn r x.index).push_app f.unop.hom (point x)).symm

theorem embed_injective [Nontrivial S.unop] :
    Function.Injective (embed (S:=S) (m:=m) (r:=r)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have ij : i = j := Gather.disjoint (Bundle.Object r)
    (point (S:=S) (r:=r) ⟨i,x⟩) (point (S:=S) (r:=r) ⟨j,y⟩) e
  subst j
  have u : point (S:=S) (r:=r) ⟨i,x⟩ = point (S:=S) (r:=r) ⟨i,y⟩ :=
    Gather.inc_injective (Bundle.Object r) i e
  exact (coordinate_point (S:=S) (r:=r) ⟨i,x⟩).symm.trans
    ((congrArg (coordinate (r:=r) i) u).trans (coordinate_point (S:=S) (r:=r) ⟨i,y⟩))

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
