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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleSheaf
public import LeanK6.Moduli.RootStacks.Equations.Atlas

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

open RootAlgebra
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r] {C D : Moduli.Tree m}

def arrowCoord (a : ArrowPoint C D r S.unop) : (arrowChart C D r).Coord →ₐ[ℂ] S.unop :=
  ((represents C D r).points _).symm a

@[simp] theorem arrowCoord_eval (a : ArrowPoint C D r S.unop) :
    ArrowPoint.push (arrowCoord a) (genericArrow C D r) = a :=
  ((represents C D r).points _).apply_symm_apply a

theorem arrowCoord_natural (a : ArrowPoint C D r S.unop) (f : T ⟶ S) :
    arrowCoord (ArrowPoint.push f.unop.hom a) = f.unop.hom.comp (arrowCoord a) := by
  apply (represents C D r).unique
  rw [arrowCoord_eval,← ArrowPoint.push_comp,arrowCoord_eval]

variable {R : Sieve S} (h : R ∈ etaleTopology S)
include h

omit [Fact (2 ≤ m)] [NeZero r] in
theorem slice_unique (a b : Slice C r S.unop)
    (e : ∀ {T : Site} (f : T ⟶ S), R f → a.push f.unop.hom.toRingHom = b.push f.unop.hom.toRingHom) :
    a = b := by
  apply Slice.eval_injective
  apply unique_algebra h
  intro T f hf
  rw [← Slice.eval_push,← Slice.eval_push,e f hf]

theorem point_unique (a b : ArrowPoint C D r S.unop)
    (e : ∀ {T : Site} (f : T ⟶ S), R f → ArrowPoint.push f.unop.hom a = ArrowPoint.push f.unop.hom b) :
    a = b := by
  apply ((represents C D r).points S.unop).symm.injective
  apply unique_algebra h
  intro T f hf
  change f.unop.hom.comp (arrowCoord a) = f.unop.hom.comp (arrowCoord b)
  rw [← arrowCoord_natural,← arrowCoord_natural,e f hf]

theorem point_glue (a : ∀ {T : Site} (f : T ⟶ S), R f → ArrowPoint C D r T.unop)
    (e : ∀ {T U : Site} (f : T ⟶ S) (hf : R f) (g : U ⟶ T),
      ArrowPoint.push g.unop.hom (a f hf) = a (g ≫ f) (R.downward_closed hf g)) :
    ∃ x : ArrowPoint C D r S.unop, ∀ {T : Site} (f : T ⟶ S) (hf : R f),
      ArrowPoint.push f.unop.hom x = a f hf := by
  obtain ⟨w,u⟩ := glue_algebra h (fun f hf => arrowCoord (a f hf)) (fun f hf g =>
    (arrowCoord_natural (a f hf) g).symm.trans (congrArg arrowCoord (e f hf g)))
  refine ⟨ArrowPoint.push w (genericArrow C D r),?_⟩
  intro T f hf
  rw [ArrowPoint.push_comp,u f hf,arrowCoord_eval]

variable {x : Slice C r S.unop} {y : Slice D r S.unop}

omit h [NeZero r] in
theorem mk_inj {a b : Slice.Arrow x y} (e : ArrowPoint.mk x y a = ArrowPoint.mk x y b) : a = b := by
  cases e
  rfl

theorem arrow_unique (a b : Slice.Arrow x y)
    (e : ∀ {T : Site} (f : T ⟶ S), R f →
      Slice.Arrow.push f.unop.hom a = Slice.Arrow.push f.unop.hom b) :
    a = b :=
  mk_inj (point_unique h _ _ (fun f hf => congrArg (ArrowPoint.mk _ _) (e f hf)))

theorem arrow_glue
    (p : ∀ {T : Site} (f : T ⟶ S), R f →
      Slice.Arrow (x.push f.unop.hom.toRingHom) (y.push f.unop.hom.toRingHom))
    (e : ∀ {T U : Site} (f : T ⟶ S) (hf : R f) (g : U ⟶ T),
      Slice.Arrow.push g.unop.hom (p f hf) = p (g ≫ f) (R.downward_closed hf g)) :
    ∃ a : Slice.Arrow x y, ∀ {T : Site} (f : T ⟶ S) (hf : R f),
      Slice.Arrow.push f.unop.hom a = p f hf := by
  obtain ⟨w,hw⟩ := point_glue (C:=C) (D:=D) (r:=r) h (fun f hf => ⟨_,_,p f hf⟩)
    (fun f hf g => congrArg (ArrowPoint.mk _ _) (e f hf g))
  have b := slice_unique h w.source x (fun f hf => congrArg ArrowPoint.source (hw f hf))
  have c := slice_unique h w.target y (fun f hf => congrArg ArrowPoint.target (hw f hf))
  subst x y
  exact ⟨w.arrow,fun f hf => mk_inj (hw f hf)⟩

end LeanK6.Divisibility.RootComparison.Etale
end
