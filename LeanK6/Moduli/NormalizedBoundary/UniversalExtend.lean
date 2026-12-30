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

public import LeanK6.Moduli.NormalizedBoundary.UniversalCompareLift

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

def LocallyConnected (F : X ⟶ (roots m r).diagram) : Prop :=
  ∀ ⦃S : Site⦄ ⦃x y : Test X S⦄, (value F x ⟶ value F y) →
    ∃ P : Sieve S, P ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), P f →
      Nonempty ((res X f).obj x ⟶ (res X f).obj y)

def appears (F : X ⟶ (roots m r).diagram) (W : Ambient m r S) : Sieve S where
  arrows := fun {T} f => ∃ x : Test X T, Nonempty (value F x ⟶ W.restrict f)
  downward_closed := by
    rintro T U f ⟨x,⟨u⟩⟩ g
    exact ⟨(res X g).obj x,⟨change F x g ≫ u.restrict g⟩⟩

namespace System
variable (p : System F)

theorem constant (h : LocallyConnected F) {x y : Test X S} (u : value F x ⟶ value F y) :
    (p.point x).val = (p.point y).val := by
  obtain ⟨P,hP,k⟩ := h u
  refine Components.unique hP _ _ fun g a => ?_
  obtain ⟨v⟩ := k g a
  rw [← p.base,← p.base,p.agree v]

def entry (f : T ⟶ S) (a : appears F W f) : Fiber (W.restrict f) :=
  Fiber.change a.choose_spec.some (p.point a.choose)

theorem entry_val (h : LocallyConnected F) (f : T ⟶ S) (a : appears F W f)
    (x : Test X T) (u : value F x ⟶ W.restrict f) :
    (p.entry f a).val = (p.point x).val := p.constant h (a.choose_spec.some ≫ inv u)

theorem extend (h : LocallyConnected F) (c : appears F W ∈ etaleTopology S) :
    ∃ e : Fiber W, ∀ ⦃T : Site⦄ (f : T ⟶ S) (x : Test X T), (value F x ⟶ W.restrict f) →
      e.val.pull f = (p.point x).val := by
  have coherence {T U : Site} (f : T ⟶ S) (a : appears F W f) (g : U ⟶ T) :
      (p.entry f a).pull g = p.entry (g ≫ f) ((appears F W).downward_closed a g) := by
    apply Subtype.ext
    refine Eq.trans (p.base a.choose g).symm ?_
    exact (p.entry_val h _ _ _ (change F a.choose g ≫ a.choose_spec.some.restrict g)).symm
  obtain ⟨e,k,_⟩ := Fiber.glue c (fun f a => p.entry f a) coherence
  refine ⟨e,fun ⦃T⦄ f x u => ?_⟩
  have a : appears F W f := ⟨x,⟨u⟩⟩
  exact (congrArg Subtype.val (k f a)).trans (p.entry_val h f a x u)

end System

def Extends (F : X ⟶ (roots m r).diagram) (e : Fiber W) : Prop :=
  ∀ (L : X ⟶ diagram m r) (_ : L ≫ forget m r ≅ F)
    ⦃T : Site⦄ (f : T ⟶ S) (x : Test X T), (value F x ⟶ W.restrict f) →
      e.val.pull f = (send L x).components

theorem UniqueLift.extend (h : UniqueLift F) (k : LocallyConnected F)
    (c : appears F W ∈ etaleTopology S) : ∃! e : Fiber W, Extends F e := by
  let L := h.choose
  let a : L ≫ forget m r ≅ F := h.choose_spec.choose
  let p := Mappings.system (F:=F) (CostructuredArrow.mk a.hom)
  obtain ⟨e,d⟩ := p.extend k c
  refine ⟨e,fun G b ⦃T⦄ f x u => (d f x u).trans (h.same a b x),fun v hv => ?_⟩
  apply Subtype.ext
  refine Components.unique c _ _ ?_
  rintro T f ⟨x,⟨u⟩⟩
  exact (hv L a f x u).trans (d f x u).symm

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
