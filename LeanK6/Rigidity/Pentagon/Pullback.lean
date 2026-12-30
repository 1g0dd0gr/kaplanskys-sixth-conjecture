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

public import LeanK6.Rigidity.BoundaryForms.Band
public import LeanK6.Rigidity.BoundaryForms.Direction
public import LeanK6.Rigidity.Boundary.Tangent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod

variable {m n l r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n} {hl : 2 ≤ l}
    {f : Twisted m r →* Twisted n r} {g : Twisted n r →* Twisted l r}
    {h : Twisted m r →* Twisted l r} {V G : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (u : Period ℂ G V) (τ : Twisted l r →* G) (ss : Semisimple (u.T.comp τ))

abbrev applied (F : Slice hm hl h) (x : Labelled m r) (v : (stack r hm).K.E) : V :=
  Tangent.pullForm F.chart (s := stack r hm) (t := stack r hl) F.hol
    ((stack r hl).form (u.T.comp τ) (cls (u.pull τ))) x v

include ss in
theorem applied_eq (F : Slice hm hl h) (x : Labelled m r) (v : (stack r hm).K.E) :
    applied u τ F x v =
      Tangent.differential (stack r hm)
        ((stack r hm).form (u.T.comp (τ.comp h)) (cls (u.pull (τ.comp h)))) x v :=
  Tangent.pullForm_eq F.chart (s := stack r hm) (t := stack r hl) F.hol
    _ ss (cls (u.pull τ)) x v

include ss in
theorem applied_comp (S : Slice hm hn f) (F : Slice hn hl g)
    (x : Labelled m r) (v : (stack r hm).K.E) :
    applied u τ (S.comp F) x v = applied u τ F (S.lift x) (S.direction x v) := by
  have hF : theory.Alg (stack r hn) (stack r hl) F.chart := F.hol
  have hS : theory.Alg (stack r hm) (stack r hn) S.chart := S.hol
  exact (Tangent.pull_through hF hS _ ss (cls (u.pull τ)) x v).symm.trans
    (applied_eq u τ ss F (S.lift x) (S.direction x v)).symm

theorem applied_change (F : Slice hm hl h) {k : Twisted m r →* Twisted l r} (e : h = k)
    (x : Labelled m r) (v : (stack r hm).K.E) :
    applied u τ (F.change e) x v = applied u τ F x v := by
  subst k
  rfl

include ss in
theorem applied_relabel (F : Slice hm hl h) (τ' : Twisted l r →* G)
    (ss' : Semisimple (u.T.comp τ')) {j : Twisted m r →* Twisted l r}
    (F' : Slice hm hl j) (eq : ∀ g, τ (h g) = τ' (j g))
    (x : Labelled m r) (v : (stack r hm).K.E) :
    applied u τ F x v = applied u τ' F' x v := by
  rw [applied_eq u τ ss,applied_eq u τ' ss']
  rw [show τ.comp h = τ'.comp j from MonoidHom.ext eq]

end LeanK6.Divisibility.RootForms.Refinement
end
