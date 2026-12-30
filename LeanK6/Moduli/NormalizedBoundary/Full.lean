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

public import LeanK6.Moduli.NormalizedBoundary.Compare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 24000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

open Pseudofunctor
variable {P : Sieve S}

section Projection
variable {ι : Type*} {A : ι → Site} {f : ∀ i, A i ⟶ S} {X Y : Object m r S}

theorem projected_comm {D E : Descent m r f} (u : D ⟶ E)
    (q : T ⟶ S) {i j : ι} (a : T ⟶ A i) (b : T ⟶ A j) (e : a ≫ f i = q) (h : b ≫ f j = q) :
    (Object.Hom.map (u.hom i)).restrict a ≫ (Descent.transition E q a b e h).map =
      (Descent.transition D q a b e h).map ≫ (Object.Hom.map (u.hom j)).restrict b :=
  congrArg Object.Hom.map (u.comm q (i₁:=i) (i₂:=j) a b e h)

theorem canonical_comm (u : canonical f X ⟶ canonical f Y)
    (q : T ⟶ S) {i j : ι} (a : T ⟶ A i) (b : T ⟶ A j) (e : a ≫ f i = q) (h : b ≫ f j = q) :
    (Object.Hom.map (u.hom i)).restrict a ≫
      Atlas.Descent.trans (Atlas.canonical f Y.obj) q a b e h =
    Atlas.Descent.trans (Atlas.canonical f X.obj) q a b e h ≫
      (Object.Hom.map (u.hom j)).restrict b := by
  have k := projected_comm u q a b e h
  rw [canonical_restrict,canonical_restrict] at k
  exact k

def morphismOfRestrict (D E : (roots m r).Descent f)
    (p : ∀ i, Atlas.Descent.part D i ⟶ Atlas.Descent.part E i)
    (k : ∀ {T : Site} (q : T ⟶ S) {i j : ι} (a : T ⟶ A i) (b : T ⟶ A j)
      (e : a ≫ f i = q) (h : b ≫ f j = q),
      (p i).restrict a ≫ Atlas.Descent.trans E q a b e h =
        Atlas.Descent.trans D q a b e h ≫ (p j).restrict b) : D ⟶ E where
  hom := p
  comm _ q _ _ a b e h := k q a b e h

def underlyingHom (u : canonical f X ⟶ canonical f Y) :
    Atlas.canonical f X.obj ⟶ Atlas.canonical f Y.obj :=
  morphismOfRestrict _ _ (fun i => Object.Hom.map (u.hom i))
    (@fun _ q _ _ a b e h => canonical_comm u q a b e h)

end Projection

theorem same_components (hp : P ∈ etaleTopology S) {X Y : Object m r S}
    (u : canonical (Atlas.members P) X ⟶ canonical (Atlas.members P) Y) :
    X.components = Y.components :=
  Components.unique hp _ _ fun f hf =>
    (show X.restrict f ⟶ Y.restrict f from u.hom (P.arrows.categoryMk f hf)).agree

variable (hp : P ∈ etaleTopology S) {X Y : Object m r S}

def preimage (u : canonical (Atlas.members P) X ⟶ canonical (Atlas.members P) Y) : X ⟶ Y :=
  ⟨(Atlas.fullyFaithful (roots m r) hp).preimage (underlyingHom u),same_components hp u⟩

theorem preimage_apply (u : canonical (Atlas.members P) X ⟶ canonical (Atlas.members P) Y) :
    (preimage hp u).map = (Atlas.fullyFaithful (roots m r) hp).preimage (underlyingHom u) := rfl

theorem underlyingHom_map (u : X ⟶ Y) :
    underlyingHom (((diagram m r).toDescentData (Atlas.members P)).map u) =
      ((roots m r).diagram.toDescentData (Atlas.members P)).map u.map :=
  DescentData.hom_ext fun _ => rfl

theorem preimage_map (u : X ⟶ Y) :
    preimage hp (((diagram m r).toDescentData (Atlas.members P)).map u) = u := by
  apply Object.Hom.ext
  rw [preimage_apply,underlyingHom_map]
  exact (Atlas.fullyFaithful (roots m r) hp).preimage_map u.map

theorem map_preimage (u : canonical (Atlas.members P) X ⟶ canonical (Atlas.members P) Y) :
    ((diagram m r).toDescentData (Atlas.members P)).map (preimage hp u) = u := by
  apply DescentData.hom_ext
  intro i
  apply Object.Hom.ext
  change (preimage hp u).map.restrict i.obj.hom = _
  rw [preimage_apply]
  exact congrArg (fun v => v.hom i)
    ((Atlas.fullyFaithful (roots m r) hp).map_preimage (underlyingHom u))

def fullyFaithful (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (hp : P ∈ etaleTopology S) :
    ((diagram m r).toDescentData (Atlas.members P)).FullyFaithful where
  preimage u := preimage hp u
  preimage_map u := preimage_map hp u
  map_preimage u := map_preimage hp u

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
