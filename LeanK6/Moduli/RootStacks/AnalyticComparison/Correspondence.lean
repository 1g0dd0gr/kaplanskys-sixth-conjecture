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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Bundle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

namespace Correspondence
open Reindex

variable (P : Correspondence A B) {N : Type} [TopologicalSpace N] {f : C(N,A.Obj)}

def Compatible : Prop := ∀ {Y : Type} [TopologicalSpace Y]
    (x y : C(Y,P.X)) (a : ∀ t, P.base (x t) ⟶ P.base (y t)),
    Continuous (fun t => pack (a t)) ↔ Continuous (fun t => pack (P.code (x t) (y t) (a t)))

def span (h : P.Compatible) : Span A B where
  toCorrespondence := P
  continuous_iff := h

def normal (h : Covers A f) : Correspondence (atlas A f) B where
  X := Bundle A f P.base
  base := Bundle.first A f P.base
  over := P.over.comp (Bundle.second _ _ _)
  left := Bundle.left P.left
  right := composeSections P.right (Bundle.right h)
  code x y := (x.transport y).trans (P.code x.frame y.frame)
  code_id x := (congrArg (P.code _ _) x.transport_id).trans (P.code_id x.frame)
  code_comp x y z p q :=
    (congrArg (P.code _ _) (x.transport_comp y z p q)).trans (P.code_comp _ _ _ _ _)

variable [Regular A] [Regular B] (h : Covers A f) (k : (P.normal h).Compatible)

abbrev liftSpan := (comparison h).symm
abbrev target := (P.normal h).span k

def equivalence (Y : Type) [TopologicalSpace Y] : Family A Y ≌ Family B Y :=
  ((liftSpan h).equivalence Y).trans ((P.target h k).equivalence Y)

theorem pull_equivalence (q : C(Z,Y)) :
    Family.pull A q ⋙ (P.equivalence h k Z).functor =
      (P.equivalence h k Y).functor ⋙ Family.pull B q := rfl

def align {x : P.X} {n : (atlas A f).Obj} (p : (liftSpan h).Match (P.base x) n) :
    (P.target h k).Match n (P.over x) :=
  ⟨⟨p.point.chart,x,p.point.iso ≫ eqToHom p.src⟩,p.tgt,rfl⟩

omit [Regular B] in
theorem align_map {x y : P.X} {n m : (atlas A f).Obj}
    (p : (liftSpan h).Match (P.base x) n) (q : (liftSpan h).Match (P.base y) m)
    (a : P.base x ⟶ P.base y) :
    (P.align h k p).map (P.align h k q) (p.map q a) = P.code x y a := by
  rcases p with ⟨⟨i,z,u⟩,e,r⟩
  rcases q with ⟨⟨j,w,v⟩,d,s⟩
  change z = P.base x at e
  change w = P.base y at d
  change i = n at r
  change j = m at s
  subst z w n m
  simp [align,Span.Match.map,target,span,normal,liftSpan,comparison,Span.symm,Bundle.transport,
    Bundle.first,Bundle.second,Reindex.forget]

omit [Regular B] in
theorem align_near {x : C(Y,P.X)} {n : Y → (atlas A f).Obj}
    (p : ∀ t, (liftSpan h).Match (P.base (x t)) (n t)) {i : Y}
    (hp : Near (fun t => (p t).point) i) :
    Near (fun t => (P.align h k (p t)).point) i := by
  obtain ⟨s,hs,u⟩ := hp
  refine ⟨s,hs,continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  let q : C(s,Bundle A f (.id _)) := ⟨_,continuousOn_iff_continuous_domRestrict.mp u⟩
  have hp' := Bundle.cont_iso q
  have e (t : s) : pack (q t).iso = pack ((p t).point.iso ≫ eqToHom (p t).src) := by
    exact (show ∀ {a b c : A.Obj} (r : a ⟶ b) (e : b = c), pack r = pack (r ≫ eqToHom e)
      from by intros; subst_vars; simp) _ _
  exact continuous_induced_rng.mpr ((((Bundle.first _ _ _).comp q).continuous).prodMk
    ((x.continuous.comp continuous_subtypeVal).prodMk (hp'.congr e)))

variable (x y : C(Y,P.X))

def link :
    (P.target h k).Link
      (((liftSpan h).send Y).obj (Family.trivial A (P.base.comp x)))
      (Family.trivial B (P.over.comp x)) where
  obj t := P.align h k (((liftSpan h).lift (Family.trivial A (P.base.comp x))).value t)
  chart i t := P.align h k (((liftSpan h).lift (Family.trivial A (P.base.comp x))).localValue i t)
  cont i := P.align_near h k _ (((liftSpan h).lift (Family.trivial A (P.base.comp x))).cont i)
  square _ t :=
    (P.align_map h k _ _ (𝟙 _)).trans (P.code_id (x t))

def onFrame : (P.equivalence h k Y).functor.obj (Family.trivial A (P.base.comp x)) ≅
    Family.trivial B (P.over.comp x) :=
  (P.target h k).compare (P.link h k x)

def frameEquiv :
    (Family.trivial A (P.base.comp x) ⟶ Family.trivial A (P.base.comp y)) ≃
      (Family.trivial B (P.over.comp x) ⟶ Family.trivial B (P.over.comp y)) :=
  (P.equivalence h k Y).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr (P.onFrame h k x) (P.onFrame h k y))

theorem frame_app (p : Family.trivial A (P.base.comp x) ⟶ Family.trivial A (P.base.comp y))
    (t : Y) : (P.frameEquiv h k x y p).app t = P.code (x t) (y t) (p.app t) := by
  have e : P.frameEquiv h k x y p =
      (P.link h k x).map (P.link h k y) (((liftSpan h).send Y).map p) := by
    apply (cancel_epi (P.onFrame h k x).hom).mp
    change (P.onFrame h k x).hom ≫ (P.onFrame h k x).inv ≫ _ ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
    exact (P.target h k).compare_naturality (P.link h k x) (P.link h k y) _
  rw [e]
  exact P.align_map h k _ _ (p.app t)

theorem frame_preimage (p : Family.trivial B (P.over.comp x) ⟶ Family.trivial B (P.over.comp y))
    (t : Y) : ((P.frameEquiv h k x y).symm p).app t = (P.code (x t) (y t)).symm (p.app t) := by
  apply (P.code (x t) (y t)).eq_symm_apply.mpr
  rw [← P.frame_app h k x y,Equiv.apply_symm_apply]

end Correspondence

end LeanK6.Divisibility.RootComparison
end
