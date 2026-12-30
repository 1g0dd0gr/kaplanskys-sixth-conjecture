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

public import LeanK6.Moduli.UniversalCurve.Clutching.RootPower
public import LeanK6.Moduli.UniversalCurve.Representability.Relative

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Universal

variable {t s n a : ℕ} {J : Join t s n a}
variable {x : Data t S.unop} {y : Data s S.unop} {z : Data n S.unop}

namespace Weld
variable (w : Weld J x y z)

open Data.Moving

def firstMap : Relative (S:=S) z x where
  eval f := (w.push f.unop.hom.toRingHom).select_left.contract
  natural f g p := by
    obtain ⟨_,rfl⟩ := Quotient.exists_rep p
    rfl

def secondMap : Relative (S:=S) z y where
  eval f := (w.push f.unop.hom.toRingHom).select_right.contract
  natural f g p := by
    obtain ⟨_,rfl⟩ := Quotient.exists_rep p
    rfl

def leftMap : Relative (S:=S) x z where
  eval f := (w.push f.unop.hom.toRingHom).left
  natural f g p := by
    let W := w.push f.unop.hom.toRingHom
    let W' := w.push (g ≫ f).unop.hom.toRingHom
    apply W'.recover
    · exact (w.firstMap.natural f g (W.left p)).symm.trans
        ((congrArg (baseChange _ _) (W.split_left _).1).trans (W'.split_left _).1.symm)
    · exact (w.secondMap.natural f g (W.left p)).symm.trans
        ((congrArg (baseChange _ _) (W.split_left _).2).trans
          ((marked_pull _ _ _).trans (W'.split_left _).2.symm))

def rightMap : Relative (S:=S) y z where
  eval f := (w.push f.unop.hom.toRingHom).right
  natural f g p := by
    let W := w.push f.unop.hom.toRingHom
    let W' := w.push (g ≫ f).unop.hom.toRingHom
    apply W'.recover
    · exact (w.firstMap.natural f g (W.right p)).symm.trans
        ((congrArg (baseChange _ _) (W.split_right _).1).trans
          ((marked_pull _ _ _).trans (W'.split_right _).1.symm))
    · exact (w.secondMap.natural f g (W.right p)).symm.trans
        ((congrArg (baseChange _ _) (W.split_right _).2).trans (W'.split_right _).2.symm)

theorem relative_left (u : AffineFiber (S:=S) x) :
    w.firstMap.map (w.leftMap.map u) = u ∧
    w.secondMap.map (w.leftMap.map u) = Universal.point (global (S:=S) y) none := by
  constructor
  · apply Universal.unique (available_cover u)
    intro T f h
    let W := w.push f.unop.hom.toRingHom
    exact (w.firstMap.map_local (w.leftMap.map_local (display u f h))).trans
      ((congrArg (embed (S:=T) _) (W.split_left _).1).trans (display u f h).symm)
  · apply Universal.unique (available_cover u)
    intro T f h
    let W := w.push f.unop.hom.toRingHom
    exact (w.secondMap.map_local (w.leftMap.map_local (display u f h))).trans
      ((congrArg (embed (S:=T) _) (W.split_left _).2).trans
        ((embed_marked _ _).trans (transport_marked _ _).symm))

theorem relative_right (u : AffineFiber (S:=S) y) :
    w.firstMap.map (w.rightMap.map u) =
      Universal.point (global (S:=S) x) (some (peg J)) ∧
    w.secondMap.map (w.rightMap.map u) = u := by
  constructor
  · apply Universal.unique (available_cover u)
    intro T f h
    let W := w.push f.unop.hom.toRingHom
    exact (w.firstMap.map_local (w.rightMap.map_local (display u f h))).trans
      ((congrArg (embed (S:=T) _) (W.split_right _).1).trans
        ((embed_marked _ _).trans (transport_marked _ _).symm))
  · apply Universal.unique (available_cover u)
    intro T f h
    let W := w.push f.unop.hom.toRingHom
    exact (w.secondMap.map_local (w.rightMap.map_local (display u f h))).trans
      ((congrArg (embed (S:=T) _) (W.split_right _).2).trans (display u f h).symm)

theorem relative_recover {u v : AffineFiber (S:=S) z}
    (h : w.firstMap.map u = w.firstMap.map v) (g : w.secondMap.map u = w.secondMap.map v) :
    u = v := by
  apply Universal.unique (etaleTopology.intersection_covering (available_cover u) (available_cover v))
  intro T f l
  let W := w.push f.unop.hom.toRingHom
  rw [display u f l.1,display v f l.2]
  apply congrArg
  apply W.recover
  · have a := w.firstMap.map_local (display u f l.1)
    rw [h] at a
    exact (embed (S:=T) _).injective (a.symm.trans (w.firstMap.map_local (display v f l.2)))
  · have a := w.secondMap.map_local (display u f l.1)
    rw [g] at a
    exact (embed (S:=T) _).injective (a.symm.trans (w.secondMap.map_local (display v f l.2)))

theorem relative_meet (p : AffineFiber (S:=S) x) (q : AffineFiber (S:=S) y) :
    w.leftMap.map p = w.rightMap.map q ↔
      p = Universal.point (global (S:=S) x) (some (peg J)) ∧
      q = Universal.point (global (S:=S) y) none := by
  constructor
  · intro e
    have h := w.relative_left p
    rw [e] at h
    exact ⟨h.1.symm.trans (w.relative_right q).1,(w.relative_right q).2.symm.trans h.2⟩
  · rintro ⟨h,g⟩
    exact w.relative_recover
      ((w.relative_left p).1.trans (h.trans (w.relative_right q).1.symm))
      ((w.relative_left p).2.trans (g.symm.trans (w.relative_right q).2.symm))

end Weld
end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
