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

public import LeanK6.LinkInvariants.SphericalLinks.Motion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.SphericalLinks

open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid
open Set Filter Topology

structure Colored (A : Type) where
  components : Type
  [finite : Finite components]
  link : SphereLink components
  frame : SphereFraming link
  color : components → A

attribute [instance] Colored.finite

variable {A C B : Type} [Finite C] [Finite B] {L M : SphereLink C}
  {F : SphereFraming L} {G : SphereFraming M} {a : C → A}

def labeled (F : SphereFraming L) (a : C → A) : Colored A := ⟨C,L,F,a⟩

inductive Step : Colored A → Colored A → Prop where
  | move {C : Type} [Finite C] {L M : SphereLink C} {F : SphereFraming L} {G : SphereFraming M}
      (a : C → A) (h : RibbonMotion F G) : Step (labeled F a) (labeled G a)
  | relabel {C B : Type} [Finite C] [Finite B] {L : SphereLink C} {M : SphereLink B}
      {F : SphereFraming L} {G : SphereFraming M} {a : C → A} {b : B → A}
      (h : Reparametrization F G a b) : Step (labeled F a) (labeled G b)

def Class (A : Type) := Quot (Step (A:=A))

def classOf (F : SphereFraming L) (a : C → A) : Class A :=
  Quot.mk _ (labeled F a)

theorem motion_class (H : RibbonMotion F G) (a : C → A) : classOf F a = classOf G a :=
  Quot.sound (Step.move a H)

theorem relabel_class {M : SphereLink B} {G : SphereFraming M} {b : B → A}
    (h : Reparametrization F G a b) : classOf F a = classOf G b :=
  Quot.sound (Step.relabel h)

def count (J : Class A) : ℕ :=
  Quot.lift (fun t : Colored A => Nat.card t.components) (by
    intro X Y r
    cases r with
    | move => rfl
    | relabel h => exact Nat.card_congr h.components) J

theorem count_class (F : SphereFraming L) (a : C → A) :
    count (classOf F a) = Nat.card C := rfl

theorem class_induction {P : Class A → Prop} (J : Class A)
    (h : ∀ {C : Type} [Finite C] {L : SphereLink C} (F : SphereFraming L) (a : C → A),
      P (classOf F a)) : P J :=
  Quot.inductionOn J (fun X => h X.frame X.color)

def Represents (J : Class A) (D : FramedLink A) : Prop :=
  ∃ (X : Colored A), classOf X.frame X.color = J ∧ Displays X.frame X.color D

theorem representative (F : SphereFraming L) (a : C → A) {D : FramedLink A}
    (h : Displays F a D) : Represents (classOf F a) D :=
  ⟨labeled F a,rfl,h⟩

theorem represents (J : Class A) : ∃ D, Represents J D := by
  induction J using class_induction with
  | h F c =>
    obtain ⟨D,h⟩ := planar_exists F c
    exact ⟨D,representative F c (.planar h)⟩

theorem realized (D : FramedLink A) : ∃ J, Represents J D := by
  obtain ⟨C,inst,L,F,c,h⟩ := spatial_exists D
  exact ⟨_,representative F c h⟩

variable {J : Class A} {D : FramedLink A}

theorem Represents.empty (r : Represents J D) (h : count J = 0) : D = FramedLink.none A := by
  obtain ⟨X,rfl,d⟩ := r
  have : IsEmpty X.components := by
    rw [count_class] at h
    by_contra! ne
    exact Nat.card_pos.ne' h
  exact d.empty

theorem Represents.braid (r : Represents J D) :
    ∃ (S : Stereo) (p : List A) (u : Script p p), Realizes S u D ∧ D = Closure.close u.draw := by
  obtain ⟨⟨C,L,H,col⟩,_,d⟩ := r
  change Displays H col D at d
  cases d with
  | planar h =>
    obtain ⟨S,p,u,h,_,e⟩ := h.braid
    exact ⟨S,p,u,h,e⟩
  | @annular S p u D h => exact ⟨S,p,u,h,h.closure⟩

end LeanK6.Divisibility.SphericalLinks
end

