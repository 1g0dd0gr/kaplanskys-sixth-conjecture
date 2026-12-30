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

public import LeanK6.Moduli.Stacks.Orbifolds.ClassEquivalence
public import LeanK6.Rigidity.BoundaryForms.Boundary
public import LeanK6.Moduli.MarkedSpheres.Trivalent
public import LeanK6.Rigidity.SphereActions.Rim
public import LeanK6.Moduli.MarkedSpheres.MarkRotation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.ThreePoint
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold Cochain Canonical Harmonic
open Moduli.Partitions Moduli.Grafted
open LeanK6.PeriodMaps.Sphere.Geo
open scoped CategoryTheory.Prod
open scoped Classical

variable {r : ℕ} [NeZero r]

def point (r : ℕ) [NeZero r] : Point (rooted 2 r) := ⟨(trivalent 2 r).proj⟩

def gerbe (r : ℕ) [NeZero r] : (rootAtlas 2 r).Orb ≌ Point (rooted 2 r) := by
  have : Nonempty (rooted 2 r).space := ⟨(point r).lift⟩
  have : Subsingleton (rooted 2 r).space :=
    inferInstanceAs (Subsingleton (Stable 2 r))
  have : ContinuousConstSMul (rooted 2 r).group (rooted 2 r).space :=
    inferInstanceAs (ContinuousConstSMul (Gauge 2 r) (Stable 2 r))
  exact Action.presentationEquivalence (rooted 2 r)

def lift (r : ℕ) [NeZero r] :
    ((point r) ⟶ (point r)) ≃* (rootPoint (trivalent 2 r).proj ⟶ rootPoint (trivalent 2 r).proj) where
  __ := (gerbe r).fullyFaithfulInverse.homEquiv
  map_mul' p q := (gerbe r).inverse.map_comp p q

def deck (r : ℕ) [NeZero r] : (rooted 2 r).group ≃* Twisted 2 r :=
  ((Point.atVertex (point r)).trans (lift r)).trans (root_loops le_rfl (trivalent 2 r))

theorem turns_deck (g : (rooted 2 r).group) : turns 2 r (deck r g) = g := by
  have : Nonempty (rooted 2 r).space := ⟨(point r).lift⟩
  have : Subsingleton (rooted 2 r).space :=
    inferInstanceAs (Subsingleton (Stable 2 r))
  let p := trivalent 2 r
  exact (root_labels le_rfl p p (lift r (Point.atVertex (point r) g))).trans
    (Action.label_route (rooted 2 r) ⟨p.proj⟩ ⟨p.proj⟩ g)

theorem deck_turns (t : Twisted 2 r) : deck r (turns 2 r t) = t := by
  obtain ⟨g,rfl⟩ := (deck r).surjective t
  rw [turns_deck]

def stabilizer (p : Labelled 2 r) : Twisted 2 r ≃* Automorphisms p where
  toFun t := ⟨t,Subsingleton.elim _ _⟩
  invFun t := t.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem no_nodes (C : Moduli.Tree 2) : IsEmpty C.Node := by
  refine ⟨fun V => ?_⟩
  have h := (Finset.card_lt_iff_ne_univ V.val.val).mpr V.property
  rw [Fintype.card_fin] at h
  exact h.not_ge (Moduli.Tree.cut V).property.2

def markFlags (C : Moduli.Tree 2) (r : ℕ) [NeZero r] :
    C.Flags r ≃* (Option (Fin 2) → Phase r) where
  toFun a := a.1
  invFun a := (a,1)
  left_inv _ := Prod.ext rfl (funext fun V => (no_nodes C).false V |>.elim)
  right_inv _ := rfl
  map_mul' _ _ := rfl

def rotations (r : ℕ) [NeZero r] : (rooted 2 r).group ≃* (Option (Fin 2) → Phase r) :=
  let p := trivalent 2 r
  (((deck r).trans (stabilizer p)).trans (rootCharacters le_rfl p)).trans
    (markFlags (reconstruct p.proj) r)

theorem rotation_at (i : Option (Fin 2)) (z : Four.Root r) :
    rotations r (turns 2 r (atMark r i z)) = fun j => if i = j then angle r z else 1 := by
  let p := trivalent 2 r
  change (rootCharacters le_rfl p (stabilizer p (deck r (turns 2 r (atMark r i z))))).1 = _
  rw [deck_turns]
  exact congrArg Prod.fst (characters_mark i z le_rfl p)

theorem finite : Finite (rooted 2 r).group :=
  Finite.of_injective _ (rotations r).injective

theorem class_zero (E : LocalSystem (rootAtlas 2 r).Orb) (a : E.H) : a = 0 := by
  let e := (gerbe r).symm
  let L := E.pull e.functor
  apply (E.classEquivalence e).injective
  rw [map_zero]
  apply Point.restrict_injective L (point r)
  rw [map_zero]
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _
    (Point.restrict L (point r) (E.classEquivalence e a))
  rw [← hz]
  have : Finite (rooted 2 r).group := finite
  let p := Cochain.rep (Point.rho L (point r)) z
  exact (Cochain.class_zero p).mpr (Period.finite_group p)

theorem pull_zero {m : ℕ} (hm : 2 ≤ m) (size : m+1 = 3) {G V : Type}
    [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Twisted m r →* G) (onto : Function.Surjective f) (ρ : G →* Module.End ℂ V)
    (a : H1 ρ) : a = 0 := by
  obtain rfl : m = 2 := by omega
  have : Finite (G ⧸ f.range) := by
    rw [MonoidHom.range_eq_top.mpr onto]
    infer_instance
  exact (orderedPull_zero hm ρ f a).mp (class_zero _ (orderedPull hm ρ f a))

end LeanK6.Divisibility.RootForms.ThreePoint
end
