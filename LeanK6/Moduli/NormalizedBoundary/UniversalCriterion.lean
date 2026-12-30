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

public import LeanK6.Moduli.NormalizedBoundary.UniversalProperty
public import LeanK6.Moduli.NormalizedBoundary.UniversalModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

variable {F : X ⟶ (roots m r).diagram} {D : Cut m} {W : Ambient m r S}

structure PresentsBranch (F : X ⟶ (roots m r).diagram) (D : Cut m) : Prop where
  vanishes : ∀ {S : Site} (x : Test X S), Vanishes D (value F x)
  covers : ∀ i : TreeIndex m,
    ∃ P : Sieve (Model.base r i D), P ∈ etaleTopology (Model.base r i D) ∧
      ∀ {T : Site} (f : T ⟶ Model.base r i D), P f →
        ∃ x : Test X T, Nonempty (value F x ⟶ (Model.obj r i D).restrict f)
  connected : ∀ {S : Site} {x y : Test X S}, (value F x ⟶ value F y) →
    ∃ P : Sieve S, P ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), P f →
      Nonempty ((res X f).obj x ⟶ (res X f).obj y)

def flatRefinement (P : Sieve S) : Sieve S where
  arrows := fun {T} f => ∃ (U : Site) (a : U ⟶ S) (b : T ⟶ U),
    P a ∧ a.unop.hom.toRingHom.Flat ∧ b ≫ a = f
  downward_closed := by
    rintro T V f ⟨U,a,b,ha,hb,rfl⟩ g
    exact ⟨U,a,g ≫ b,ha,hb,rfl⟩

theorem flat_refines {P : Sieve S} (hp : P ∈ etaleTopology S) :
    flatRefinement P ∈ etaleTopology S := by
  apply covers_etale
  intro p hp'
  obtain ⟨U,a,h,k,q,hq,e⟩ := jointly_of_mem hp p hp'
  exact ⟨U,a,⟨U,a,𝟙 _,h,(RingHom.Etale.iff_flat_and_formallyUnramified.mp k).1,rfl⟩,k,q,hq,e⟩

namespace System

def Selects (p : System F) (D : Cut m) (W : Ambient m r S) : Prop :=
  ∀ ⦃T : Site⦄ (f : T ⟶ S) (x : Test X T), (value F x ⟶ W.restrict f) →
    (p.point x).val = Components.oneAt T.unop D

variable {p : System F}

theorem Selects.pull (h : p.Selects D W) (f : T ⟶ S) : p.Selects D (W.restrict f) :=
  fun ⦃_⦄ g x u => h (g ≫ f) x u

theorem Selects.change {Z : Ambient m r S} (h : p.Selects D W) (u : W ⟶ Z) : p.Selects D Z :=
  fun ⦃_⦄ g x a => h g x (a ≫ (inv u).restrict g)

theorem Selects.local {P : Sieve S} (hp : P ∈ etaleTopology S)
    (h : ∀ {T : Site} (f : T ⟶ S), P f → p.Selects D (W.restrict f)) : p.Selects D W := by
  intro T f x u
  refine Components.unique (etaleTopology.pullback_stable f hp) _ _ fun {U} g a => ?_
  rw [Components.pull_oneAt,← p.base]
  exact h (g ≫ f) a (𝟙 U) _ (Universal.change F x g ≫ u.restrict g)

theorem Selects.of_image (w : PresentsBranch F D) {x : Test X S}
    (h : (p.point x).val = Components.oneAt S.unop D) : p.Selects D (value F x) := by
  intro T f y u
  obtain ⟨P,hP,k⟩ := w.connected (u ≫ inv (Universal.change F x f))
  refine Components.unique hP _ _ fun g a => ?_
  obtain ⟨v⟩ := k g a
  rw [← p.base,p.agree v,p.base,p.base,h,Components.pull_oneAt]

theorem Selects.model (p : System F) (w : PresentsBranch F D) (i : TreeIndex m) :
    p.Selects D (Model.obj r i D) := by
  obtain ⟨P,hP,k⟩ := w.covers i
  apply Selects.local (flat_refines hP)
  rintro T f ⟨U,a,b,ha,hb,rfl⟩
  obtain ⟨x,⟨u⟩⟩ := k a ha
  have h : (p.point x).val = Components.oneAt U.unop D :=
    Model.forced r i D a hb (Fiber.change u (p.point x))
  exact ((Selects.of_image w h).change u).pull b

theorem Selects.branch (p : System F) (w : PresentsBranch F D) (h : Vanishes D W) :
    p.Selects D W := by
  apply Selects.local W.cover
  intro T f a
  obtain ⟨g,⟨u⟩⟩ := Model.factor (presentationAt W f a) (h.pull f)
  exact ((Selects.model p w _).pull g).change u

end System

theorem PresentsBranch.unique (w : PresentsBranch F D) : UniqueLift F := by
  apply (uniqueLift_iff F).mpr
  refine ⟨fixedSystem F D w.vanishes,trivial,fun p _ => System.ext fun {S} x => ?_⟩
  exact System.Selects.branch p w (w.vanishes x) (𝟙 S) x (𝟙 _)

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
