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

public import LeanK6.Rigidity.Pentagon.Expansion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Graft

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open Orbifold

variable {n : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n} {f : Twisted m r →* Twisted n r}

theorem arrow_heq {A B : Type} [Category.{0} A] [Category.{0} B]
    {F G : A ⥤ B} (e : F = G) {x y : A} (u : x ⟶ y) :
    HEq (F.map u) (G.map u) := by
  subst G
  rfl

theorem cancel_model {F G : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb}
    (e : rootModel hm ⋙ F = rootModel hm ⋙ G) : F = G := by
  have onto (x : (rootAtlas m r).Orb) : ∃ p, (rootModel hm).obj p = x :=
    ⟨modelPoint (Gluing.representative x),Gluing.projects x⟩
  apply CategoryTheory.Functor.hext
  · intro x
    obtain ⟨p,rfl⟩ := onto x
    exact congrArg (fun U => U.obj p) e
  intro x y u
  obtain ⟨p,rfl⟩ := onto x
  obtain ⟨q,rfl⟩ := onto y
  obtain ⟨v,rfl⟩ := (rootModel hm).map_surjective u
  exact arrow_heq e v

theorem slice_eq (F G : Slice hm hn f) (h : ∀ x, F.lift x = G.lift x) : F = G := by
  have l := funext h
  have c : F.chart = G.chart := by
    cases F
    cases G
    cases l
    rfl
  have e : F.base = G.base := by
    apply cancel_model (hm:=hm)
    rw [← F.square,← G.square]
    exact congrArg (fun R => Point.map R ⋙ rootModel hn) c
  cases F
  cases G
  cases l
  cases e
  rfl

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
