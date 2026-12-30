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

public import LeanK6.Rigidity.BoundaryStrata.Shape
public import LeanK6.Rigidity.BoundaryForms.Filling

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Strata
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold
open scoped Classical

variable {m r : ℕ} [NeZero r]
open Slots

variable {n n' s t a : ℕ} {D : Type} [Groupoid.{0} D]
  {hm : 2 ≤ m} {hn : 2 ≤ n} {hn' : 2 ≤ n'} {β β' : ℕ → ℕ}
  {f : Twisted m r →* Twisted n r}

def preserves (U : Gluing D hm hn f) (d : D) : Prop :=
  ∀ (x : Labelled m r) (k : ℕ), freedom x k → freedom ((U.slice d).lift x) k

theorem change (U : Gluing D hm hn f) {g : Twisted m r →* Twisted n r}
    (e : f = g) {d : D} (h : preserves U d) : preserves (U.change e) d := by
  subst g
  exact h

theorem resize {h : Cuts β m n} {h' : Cuts β' m n'}
    (U : Gluing D hm hn (band r h)) (e : n = n') (w : ∀ a, a ≤ m → β a = β' a)
    {d : D} (p : preserves U d) : preserves (Slots.resize (h':=h') (hn':=hn') U e w) d := by
  subst n'
  unfold Slots.resize
  exact change _ _ p

theorem outer (U : Gluing D hm hn f) (J : Join n s t a) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (P : D ⥤ (rootAtlas s r).Orb) {d : D} (p : preserves U d)
    (q : Trivalent (Gluing.representative (P.obj d))) : preserves (U.outer J hs ht P) d := by
  unfold Gluing.outer
  apply change
  intro x k h
  exact graft J hn hs (p x k h) ((rigid_iff _).mpr q)

theorem inner (U : Gluing D hm hn f) (J : Join s n t a) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (P : D ⥤ (rootAtlas s r).Orb) {d : D} (p : preserves U d)
    (q : Trivalent (Gluing.representative (P.obj d))) : preserves (U.inner J hs ht P) d := by
  unfold Gluing.inner
  apply change
  intro x k h
  have e := graft J hs hn ((rigid_iff _).mpr q) (p x k h)
  rw [zero_add] at e
  exact e

def rigid (d : Parameters β m r) : Prop := ∀ i, Trivalent (Gluing.representative (d i))

def disks (β : ℕ → ℕ) (m r : ℕ) [NeZero r] : Parameters β m r :=
  fun j => rootPoint (trivalent (size β j.val.val) r).proj

theorem disks_rigid (β : ℕ → ℕ) (m r : ℕ) [NeZero r] : rigid (disks β m r) := by
  intro i
  obtain ⟨C,h,e⟩ := is_trivalent (size β i.val.val) r
  refine ⟨C,h,?_⟩
  change Moduli.project (Spheres.lifted (trivalent (size β i.val.val) r).proj).proj = _
  rw [Spheres.lifted_proj]
  exact e

end LeanK6.Divisibility.RootForms.Strata
end
