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

public import LeanK6.Moduli.Relabeling.Lift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

namespace Coherence

universe u v w z
variable {A : Type u} [Groupoid.{v} A] {B : Type w} [Groupoid.{z} B]

def relation (A : Type u) [Groupoid.{v} A] : Setoid A where
  r x y := Nonempty (x ⟶ y)
  iseqv := ⟨fun x => ⟨𝟙 x⟩,fun ⟨a⟩ => ⟨Groupoid.inv a⟩,
    fun ⟨a⟩ ⟨b⟩ => ⟨a ≫ b⟩⟩

def representative (x : A) := (Quotient.mk (relation A) x).out

def edge (x : A) : representative x ⟶ x :=
  Classical.choice (show Nonempty (representative x ⟶ x) from
    @Quotient.exact _ (relation A) _ _ (Quotient.out_eq (Quotient.mk (relation A) x)))

theorem representative_eq {x y : A} (a : x ⟶ y) : representative x = representative y :=
  congrArg Quotient.out (show Quotient.mk (relation A) x = Quotient.mk (relation A) y from
    Quotient.sound (show Nonempty (x ⟶ y) from ⟨a⟩))

variable (F G : A ⥤ B) (e : ∀ x, F.obj x ≅ G.obj x)
  (h : ∀ x (a : x ⟶ x), F.map a ≫ (e x).hom = (e x).hom ≫ G.map a)

def via {p x : A} (a : p ⟶ x) : F.obj x ≅ G.obj x :=
  (F.mapIso (asIso a)).symm ≪≫ e p ≪≫ G.mapIso (asIso a)

include h in
theorem via_natural {p q x y : A} (k : p = q) (b : p ⟶ x) (c : q ⟶ y) (u : x ⟶ y) :
    F.map u ≫ (via F G e c).hom = (via F G e b).hom ≫ G.map u := by
  subst q
  change F.map u ≫ F.map (inv c) ≫ (e p).hom ≫ G.map c =
    (F.map (inv b) ≫ (e p).hom ≫ G.map b) ≫ G.map u
  apply (cancel_epi (F.map b)).mp
  have w := congrArg (· ≫ G.map c) (h p (b ≫ u ≫ inv c))
  simp only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_inv,Category.assoc,
    IsIso.inv_hom_id,Category.comp_id,IsIso.hom_inv_id_assoc] at w ⊢
  exact w

def align (h : ∀ x (a : x ⟶ x), F.map a ≫ (e x).hom = (e x).hom ≫ G.map a) :
    F ≅ G :=
  NatIso.ofComponents (fun x => via F G e (edge x))
    (fun {x y} u => via_natural F G e h (representative_eq u) (edge x) (edge y) u)

end Coherence

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

