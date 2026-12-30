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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionPresentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Models Universal RootComparison.Etale

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

namespace Presentation

variable (L : Presentation p s X) (H : Presentation p s Y)

def agrees (t : L.Point) (u : H.Point) (f : Z ⟶ X) (g : Z ⟶ Y) : Prop :=
  Patch.Common (P:=L.atPoint t) (Q:=H.atPoint u) L.pole H.pole
    f.unop.hom.toRingHom g.unop.hom.toRingHom

def value {D : Distance m} (h : L.patch.admissible D L.pole) (t : L.Point) :
    Homogeneous X.unop :=
  (L.atPoint t).value (q:=L.pole) h

theorem marked {D : Distance m} (h : L.patch.admissible D L.pole) (i : Option (Fin m)) :
    L.value h (.inr (L.patch.marks i)) = (L.patch.axis h).val i := rfl

end Presentation

structure Auxiliary (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) where
  allowed : ∀ {X : Site}, Presentation p s X → Prop
  enough : ∀ {X : Site} (u : space X ⟶ A) (D : Distance m),
    ∃ P : Sieve X, P ∈ etaleTopology X ∧ ∀ {Y : Site} (f : Y ⟶ X), P f →
      ∃ (Z : Site) (L : Presentation p s Z) (g : Y ⟶ Z) (t : L.Point),
        allowed L ∧ L.patch.admissible D L.pole ∧ send g ≫ L.projection t = send f ≫ u
  refinable : ∀ {X Y Z : Site} (L : Presentation p s X) (H : Presentation p s Y)
      (t : L.Point) (u : H.Point) (f : Z ⟶ X) (g : Z ⟶ Y),
    allowed L → allowed H → send f ≫ L.projection t = send g ≫ H.projection u →
      ∃ P : Sieve Z, P ∈ etaleTopology Z ∧
        ∀ {T : Site} (k : T ⟶ Z), P k → L.agrees H t u (k ≫ f) (k ≫ g)

namespace Auxiliary

variable (C : Auxiliary p s)

def allows (u : space X ⟶ A) {D : Distance m} (x : Axis X.unop D)
    (w : Homogeneous X.unop) : Prop :=
  ∃ (Y : Site) (L : Presentation p s Y) (f : X ⟶ Y) (t : L.Point)
    (h : L.patch.admissible D L.pole), C.allowed L ∧ send f ≫ L.projection t = u ∧
    x = (L.patch.axis h).push f.unop.hom.toRingHom ∧
    w = (L.value h t).push f.unop.hom.toRingHom

variable {C} {u : space X ⟶ A} {D E : Distance m} {x : Axis X.unop D}
  {y : Axis X.unop E} {w z : Homogeneous X.unop}

theorem allows.pull (h : C.allows u x w) (f : Y ⟶ X) :
    C.allows (send f ≫ u) (x.push f.unop.hom.toRingHom) (w.push f.unop.hom.toRingHom) := by
  obtain ⟨Z,L,g,t,k,hL,rfl,rfl,rfl⟩ := h
  exact ⟨Z,L,f ≫ g,t,k,hL,by rw [send_comp,Category.assoc],rfl,rfl⟩

theorem allows.mark (h : C.allows u x w) (i : Option (Fin m)) :
    C.allows (u ≫ p ≫ s i) x (x.val i) := by
  obtain ⟨Z,L,g,t,k,hL,rfl,rfl,rfl⟩ := h
  refine ⟨Z,L,g,.inr (L.patch.marks i),k,hL,?_,rfl,rfl⟩
  rw [L.at_mark,Category.assoc,← Category.assoc (L.projection t),L.over]

end Auxiliary

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
