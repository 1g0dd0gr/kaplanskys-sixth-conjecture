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

public import LeanK6.Rigidity.BoundaryForms.OrderedMarkings
public import LeanK6.Rigidity.BoundaryForms.Equivariance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

section
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))

variable {m : ℕ} {hm : 2 ≤ m} {E : LocalSystem (rootAtlas m r).Orb}
  {ss : E.Semisimple} {a : E.H}

theorem Vanishes.form (h : Vanishes hm E ss a) : baseField hm E a = 0 :=
  (field_class_iff hm E ss a).mpr h.cl

theorem Vanishes.value (h : Vanishes hm E ss a) (x : Stable m r) (v : (stack r hm).K.E) :
    baseField hm E a x v = 0 := by rw [h.form]; rfl

include sem in
theorem tree_vanishes (hp : 5 ≤ p.length) (four : OnFour D sem)
    (hm : 2 ≤ m) (f : Twisted m r →* G) (hf : f.range ≤ D.disk.range) (hs : Semisimple (u.T.comp f)) :
    Vanishes hm (system hm (u.T.comp f)) (semisimple hm _ hs) (orderedPull hm u.T f (cls u)) := by
  apply (vanishes_iff hm _ _ _).mpr
  apply (descend_zero hm (u.T.comp f) (Cochain.restrict u.T f (cls u))).mpr
  apply (restriction_zero u f).mpr
  obtain ⟨v,hv⟩ := (class_zero _).mp (tree_zero D sem hp four none)
  refine ⟨v,fun g => ?_⟩
  exact hv ⟨f g,hf ⟨g,rfl⟩⟩

end
open LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart Latitude LeanK6.GroundField
variable {J : Type} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

section

variable (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
    (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))
    (b : Disk p.length)
local notation "D" => diskPeriodLaw e T hs r hr p h y z hz
local notation "ht" => Nat.le_sub_one_of_lt (a := 2) h
local notation "F" => marking p h y r b

include hz in
theorem marked_split : Semisimple (z.T.comp F) :=
  semisimple_range z.T (D).disk F (fun x => (D).outside b x)
    (fun g => ⟨conjDisk r b (band r (outside_cuts p.length) g),rfl⟩)
    (paper_semisimple e T hs r hr p h y z hz)

abbrev MarkedZero : Prop :=
  Vanishes ht (system ht (z.T.comp F))
    (semisimple ht _ (marked_split e T hs r hr p h y z hz b))
    (orderedPull ht z.T F (cls z))

theorem marked_zero_iff : MarkedZero e T hs r hr p h y z hz b ↔ z.Principal := by
  exact (vanishes_iff _ _ _ _).trans ((Ordered.marking_zero p h y r b z.T (cls z)).trans
    (class_zero z))

theorem marked_zero (hp : 5 ≤ p.length)
    (four : OnFour D (paper_semisimple e T hs r hr p h y z hz)) :
    MarkedZero e T hs r hr p h y z hz b :=
  tree_vanishes D (paper_semisimple e T hs r hr p h y z hz) hp four ht F
    (fun _ ⟨g,hg⟩ => ⟨conjDisk r b (band r (outside_cuts p.length) g),hg⟩)
    (marked_split e T hs r hr p h y z hz b)

end

def RootMarkedVanishing : Prop :=
  ∃ N : ℕ, ∀ p : List (Fin n), (∀ i, N ≤ tally p i) →
    ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
      (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
      (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
      (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr))
      (b : Disk p.length), MarkedZero e T hs r hr p h y z hz b

theorem marked_of_four_points [Nonempty (Fin n)] (four : RootFourPointVanishing e T hs) :
    RootMarkedVanishing e T hs := by
  obtain ⟨N,hN⟩ := four
  refine ⟨max N 5,?_⟩
  intro p hp r _ hr h y z hz b
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  have five : 5 ≤ p.length := (max_le_iff.mp (hp i)).2.trans List.count_le_length
  exact marked_zero e T hs r hr p h y z hz b five
    (hN p (fun j => (max_le_iff.mp (hp j)).1) r hr h y z hz)

end LeanK6.Divisibility.RootForms
end
