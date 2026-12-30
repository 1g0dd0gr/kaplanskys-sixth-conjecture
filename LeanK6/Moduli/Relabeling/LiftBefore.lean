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

public import LeanK6.Moduli.Relabeling.LiftSquare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 68000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

variable {x y : Local m r S}

structure Before (y : Local m r S) where
  obj : Local m r S
  link : F.Link obj y

def Before.pull {F : Action m r} (p : F.Before y) (f : T ⟶ S) {z : Local m r T}
    (b : y.pull f ⟶ z) : F.Before z :=
  ⟨p.obj.pull f,inv (eqToHom (F.atLocal_pull f p.obj)) ≫ res f p.link ≫ base (y:=y) f b⟩

theorem local_before (e : (F.app S).IsEquivalence) (y : Local m r S) :
    ∃ P : Sieve S, P ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), P f →
      Nonempty (F.Before (y.pull f)) := by
  let x := (F.app S).objPreimage (frame y)
  let u : (F.app S).obj x ⟶ frame y := ((F.app S).objObjPreimageIso (frame y)).hom
  refine ⟨_,Frame.covering (Z:=S) x.value,?_⟩
  intro T f h
  obtain ⟨n⟩ := normalizes x f h
  refine ⟨⟨n.obj,?_⟩⟩
  exact (F.app T).map n.iso ≫ inv (eqToHom (F.pull f x)) ≫ res f u ≫ reset y f

variable (e : ∀ S : Site, (F.app S).IsEquivalence) (Y : Section (roots m r) S)

def before : Sieve S where
  arrows := fun {_} f => ∃ k : Y.domain f, Nonempty (F.Before (Y.obj f k))
  downward_closed := by
    rintro T U f ⟨k,⟨p⟩⟩ g
    exact ⟨Y.domain.downward_closed k g,⟨p.pull g (Y.change f k g)⟩⟩

include e in
theorem before_cover : F.before Y ∈ etaleTopology S := by
  apply etaleTopology.transitive Y.cover
  intro T f k
  obtain ⟨P,hP,l⟩ := F.local_before (e T) (Y.obj f k)
  refine etaleTopology.superset_covering ?_ hP
  intro U g h
  obtain ⟨p⟩ := l g h
  exact ⟨Y.domain.downward_closed k g,⟨⟨p.obj,p.link ≫ frameHom _ _ (Y.change f k g)⟩⟩⟩

theorem member (f : T ⟶ S) (h : F.before Y f) : Y.domain f := h.choose

def prior (f : T ⟶ S) (h : F.before Y f) : F.Before (Y.obj f (F.member Y f h)) :=
  Classical.choice h.choose_spec

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

