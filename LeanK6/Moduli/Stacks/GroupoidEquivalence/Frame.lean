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

public import LeanK6.Moduli.Stacks.Orbifolds.ClosedHermitianForm
public import LeanK6.Moduli.Stacks.Orbifolds.Uniformization
public import LeanK6.Rigidity.Cohomology.Atlas.PathCover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

structure Sections {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) where
  U : Y → Set Y
  mem : ∀ y, y ∈ U y
  op : ∀ y, IsOpen (U y)
  s : Y → Y → X
  cont : ∀ y, ContinuousOn (s y) (U y)
  proj : ∀ y, ∀ z ∈ U y, f (s y z) = z

namespace Sections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (S : Sections f)

def choose (y : Y) := S.s y y

theorem apply (y : Y) : f (S.choose y) = y := S.proj y y (S.mem y)

include S in
theorem onto : Function.Surjective f := fun y => ⟨_,S.apply y⟩

def make (h : ∀ y, ∃ U : Set Y, y ∈ U ∧ IsOpen U ∧
    ∃ a : C(U,X), ∀ z, f (a z) = z.val) : Sections f := by
  choose U mem op a e using h
  refine ⟨U,mem,op,fun y z => if hz : z ∈ U y then a y ⟨z,hz⟩ else a y ⟨y,mem y⟩,?_,?_⟩
  · intro y
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (a y).continuous.congr fun z => by simp only [domRestrict_apply, dite_eq_left z.property]
  · intro y z hz
    simp only [dite_eq_left hz]
    exact e y ⟨z,hz⟩

end Sections

structure Bridge (A : Orbifold.Atlas) (M : Cover) [TopologicalSpace M.space] where
  X : Type
  [top : TopologicalSpace X]
  base : C(X,A.Obj)
  over : C(X,M.space)
  left : Sections base
  right : Sections over
  code : ∀ x y : X, (base x ⟶ base y) ≃ {g : M.group // g • over y = over x}
  code_id : ∀ x, (code x x (𝟙 (base x))).val = 1
  code_comp : ∀ x y z (f : base x ⟶ base y) (g : base y ⟶ base z),
    (code x z (f ≫ g)).val = (code x y f).val * (code y z g).val
  continuous_code : ∀ {Y : Type} [TopologicalSpace Y] (x y : C(Y,X)) (a : ∀ u, base (x u) ⟶ base (y u)),
    Continuous (fun u => (⟨_,_,a u⟩ : Orbifold.Arrow A.Obj)) →
      IsLocallyConstant (fun u => (code (x u) (y u) (a u)).val)
  continuous_change : ∀ {Y : Type} [TopologicalSpace Y] (x y : C(Y,X)) (g : M.group)
    (e : ∀ u, g • over (y u) = over (x u)),
    Continuous (fun u => (⟨_,_,(code (x u) (y u)).symm ⟨g,e u⟩⟩ : Orbifold.Arrow A.Obj))

attribute [instance] Bridge.top

namespace Bridge
variable (P : Bridge A M) {x y z : P.X}

def tag {x y : P.X} (a : P.base x ⟶ P.base y) : M.group := (P.code x y a).val

theorem tag_smul (a : P.base x ⟶ P.base y) : P.tag a • P.over y = P.over x := (P.code x y a).property

theorem tag_id (x : P.X) : P.tag (𝟙 (P.base x)) = 1 := P.code_id x

theorem tag_comp (a : P.base x ⟶ P.base y) (b : P.base y ⟶ P.base z) :
    P.tag (a ≫ b) = P.tag a * P.tag b := P.code_comp _ _ _ a b

def change {g : M.group} (e : g • P.over y = P.over x) : P.base x ⟶ P.base y :=
  (P.code x y).symm ⟨g,e⟩

theorem tag_change {g : M.group} (e : g • P.over y = P.over x) :
    P.tag (P.change e) = g := congrArg Subtype.val ((P.code x y).apply_symm_apply ⟨g,e⟩)

theorem tag_injective {a b : P.base x ⟶ P.base y} (h : P.tag a = P.tag b) : a = b :=
  (P.code x y).injective (Subtype.ext h)

def cross {g : M.group} (e : g • P.over y = P.over x) :
    A.vertex (P.base x) ⟶ A.vertex (P.base y) := A.jump (P.change e)

theorem cross_one (x : P.X) :
    P.cross (one_smul M.group (P.over x)) = 𝟙 _ := by
  rw [cross,show P.change (one_smul M.group (P.over x)) = 𝟙 (P.base x) from
    P.tag_injective ((P.tag_change _).trans (P.tag_id x).symm),A.jump_id]

theorem cross_comp {g h : M.group} (e : g • P.over y = P.over x)
    (f : h • P.over z = P.over y) {k : M.group}
    (d : k • P.over z = P.over x) (eq : g*h = k) :
    P.cross e ≫ P.cross f = P.cross d := by
  rw [cross,cross,cross,← A.jump_comp]
  apply congrArg A.jump
  apply P.tag_injective
  rwa [P.tag_comp,P.tag_change,P.tag_change,P.tag_change]

end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

