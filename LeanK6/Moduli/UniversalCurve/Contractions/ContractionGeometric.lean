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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionAttachments
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionAtlas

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

structure Geometric (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) where
  allowed : ∀ {X : Site}, Presentation p s X → Prop
  enough : ∀ {X : Site} (u : space X ⟶ A) (D : Distance m),
    ∃ P : Sieve X, P ∈ etaleTopology X ∧ ∀ {Y : Site} (f : Y ⟶ X), P f →
      ∃ (Z : Site) (L : Presentation p s Z) (g : Y ⟶ Z) (t : L.Point),
        allowed L ∧ L.patch.geometric D L.pole ∧ send g ≫ L.projection t = send f ≫ u
  refinable : ∀ {X Y Z : Site} (L : Presentation p s X) (H : Presentation p s Y)
      (t : L.Point) (u : H.Point) (f : Z ⟶ X) (g : Z ⟶ Y),
    allowed L → allowed H → send f ≫ L.projection t = send g ≫ H.projection u →
      ∃ P : Sieve Z, P ∈ etaleTopology Z ∧
        ∀ {T : Site} (k : T ⟶ Z), P k → L.agrees H t u (k ≫ f) (k ≫ g)

namespace Geometric

variable (C : Geometric p s)

def auxiliary : Auxiliary p s where
  allowed := C.allowed
  enough u D := by
    obtain ⟨P,hP,e⟩ := C.enough u D
    refine ⟨P,hP,?_⟩
    intro Y f hf
    obtain ⟨Z,L,g,t,hL,h,k⟩ := e f hf
    exact ⟨Z,L,g,t,hL,h.admissible,k⟩
  refinable := C.refinable

def system : System p s := C.auxiliary.system

def comparison : Comparison m p := C.system.comparison

theorem marked (h : s none ≫ p = 𝟙 B) : C.comparison.Marked s := C.system.marked h

end Geometric

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
