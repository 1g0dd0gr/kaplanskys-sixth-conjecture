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

public import LeanK6.Moduli.NormalizedBoundary.Transport
public import LeanK6.Moduli.NormalizedBoundary.Sheaf
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRoot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)]
variable {S T U V : Site}

abbrev Ambient (m r : ℕ) [Fact (2 ≤ m)] (S : Site) := Section (roots m r) S

def Equations (W : Ambient m r S) (e : Components (Cut m) S.unop) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (h : W.domain f) (D : Cut m),
    (e.pull f).val D * (read (W.obj f h)).sectionVal (.inr D) = 0

abbrev Fiber (W : Ambient m r S) :=
  {e : Components (Cut m) S.unop // Equations W e}

variable {W W' : Ambient m r S} {e : Components (Cut m) S.unop}

namespace Equations

theorem change (f : T ⟶ S) (h : W.domain f) (g : U ⟶ T) (D : Cut m) :
    g.unop.hom ((e.pull f).val D * (read (W.obj f h)).sectionVal (.inr D)) = 0 ↔
    (e.pull (g ≫ f)).val D *
      (read (W.obj (g ≫ f) (W.domain.downward_closed h g))).sectionVal (.inr D) = 0 := by
  let u : Slice.Arrow (read ((W.obj f h).pull g))
      (read (W.obj (g ≫ f) (W.domain.downward_closed h g))) := W.change f h g
  rw [← u.weighted,read_pull,Slice.section_push,map_mul]
  rfl

theorem closed {P : Sieve S} (hp : P ∈ etaleTopology S)
    (k : ∀ {T : Site} (f : T ⟶ S) (h : W.domain f), P f → ∀ D : Cut m,
      (e.pull f).val D * (read (W.obj f h)).sectionVal (.inr D) = 0) :
    Equations W e := by
  intro T f h D
  refine Frame.Transport.unique_scalar (etaleTopology.pullback_stable f hp) _ _ fun g hg => ?_
  rw [map_zero]
  exact (change f h g D).mpr (k (g ≫ f) _ hg D)

theorem stable [NeZero r] (u : W ⟶ W') (k : Equations W e) : Equations W' e := by
  refine closed W.cover fun f h' h D => ?_
  let v : Slice.Arrow (read (W.obj f h)) (read (W'.obj f h')) := u.app f h h'
  exact (v.weighted D _).mp (k f h D)

theorem restrict (f : T ⟶ S) (k : Equations W e) : Equations (W.restrict f) (e.pull f) :=
  fun g h D => k (g ≫ f) h D

theorem local_of_cover {P : Sieve S} (hp : P ∈ etaleTopology S)
    (k : ∀ {T : Site} (f : T ⟶ S), P f → Equations (W.restrict f) (e.pull f)) :
    Equations W e :=
  closed hp fun f h a D => k f a (𝟙 _) h D

theorem single (x : Local m r S) :
    Equations (Section.single (A:=roots m r) x) e ↔
      ∀ D, e.val D * (read x).sectionVal (.inr D) = 0 := by
  refine ⟨fun h D => h (𝟙 S) (Sieve.top_apply _) D,?_⟩
  intro h T f _ D
  change (e.pull f).val D * (read (x.pull f)).sectionVal (.inr D) = 0
  rw [read_pull,Slice.section_push]
  change f.unop.hom (e.val D) * f.unop.hom ((read x).sectionVal (.inr D)) = 0
  rw [← map_mul,h,map_zero]

theorem oneAt_iff (D : Cut m) (W : Ambient m r S) :
    Equations W (Components.oneAt S.unop D) ↔
      ∀ {T : Site} (f : T ⟶ S) (h : W.domain f),
        (read (W.obj f h)).sectionVal (.inr D) = 0 := by
  have k {T : Site} (f : T ⟶ S) (h : W.domain f) :
      (∀ E, ((Components.oneAt S.unop D).pull f).val E *
        (read (W.obj f h)).sectionVal (.inr E) = 0) ↔
        (read (W.obj f h)).sectionVal (.inr D) = 0 := by
    rw [Components.pull_oneAt]
    exact Components.oneAt_mul_iff D fun E => (read (W.obj f h)).sectionVal (.inr E)
  constructor
  · intro p T f h
    exact (k f h).mp (p f h)
  · intro p T f h
    exact (k f h).mpr (p f h)

end Equations

namespace Fiber

def pull (e : Fiber W) (f : T ⟶ S) : Fiber (W.restrict f) :=
  ⟨e.val.pull f,Equations.restrict f e.property⟩

theorem pull_id (e : Fiber W) : e.pull (𝟙 S) = e := rfl

theorem pull_comp (e : Fiber W) (f : T ⟶ S) (g : U ⟶ T) :
    (e.pull f).pull g = e.pull (g ≫ f) := rfl

def change [NeZero r] (u : W ⟶ W') : Fiber W ≃ Fiber W' where
  toFun e := ⟨e.val,Equations.stable u e.property⟩
  invFun e := ⟨e.val,Equations.stable (inv u) e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem change_pull [NeZero r] (u : W ⟶ W') (e : Fiber W) (f : T ⟶ S) :
    (change u e).pull f = change (u.restrict f) (e.pull f) := rfl

variable {P : Sieve S} (h : P ∈ etaleTopology S)
include h

theorem unique (e d : Fiber W)
    (k : ∀ {T : Site} (f : T ⟶ S), P f → e.pull f = d.pull f) : e = d :=
  Subtype.ext (Components.unique h _ _ fun f hf => congrArg Subtype.val (k f hf))

theorem glue (p : ∀ {T : Site} (f : T ⟶ S), P f → Fiber (W.restrict f))
    (a : ∀ {T U : Site} (f : T ⟶ S) (hf : P f) (g : U ⟶ T),
      (p f hf).pull g = p (g ≫ f) (P.downward_closed hf g)) :
    ∃! e : Fiber W, ∀ {T : Site} (f : T ⟶ S) (hf : P f), e.pull f = p f hf := by
  obtain ⟨d,hd,_⟩ := Components.glue h (fun f hf => (p f hf).val)
    (fun f hf g => congrArg Subtype.val (a f hf g))
  have b : Equations W d :=
    Equations.local_of_cover h fun f hf => (hd f hf).symm ▸ (p f hf).property
  let e : Fiber W := ⟨d,b⟩
  have he {T : Site} (f : T ⟶ S) (hf : P f) : e.pull f = p f hf := Subtype.ext (hd f hf)
  exact ⟨e,he,fun q hq => unique h q e fun f hf => (hq f hf).trans (he f hf).symm⟩

end Fiber

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
