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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Patch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

namespace Contraction


open LeanK6.Divisibility.Algebraic
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered
open Models Universal RootComparison.Etale

variable {A B : SchemeOver} {m : ℕ} {X Y Z : Site}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

namespace Projected

variable (J : Projected p s X) (L : Projected p s Y)

def refinement (t : J.read.Point) (u : L.read.Point) (f : Z ⟶ X) (g : Z ⟶ Y) : Prop :=
  ∃ (H : ProjectedPatch m Z.unop) (w : H.Point) (c d : Pole H.l)
    (F : (J.read.atPoint t).Restriction (H.read w) f.unop.hom.toRingHom J.pole c)
    (G : (L.read.atPoint u).Restriction (H.read w) g.unop.hom.toRingHom L.pole d),
      F.compatible ∧ G.compatible

theorem agrees {t : J.read.Point} {u : L.read.Point} {f : Z ⟶ X} {g : Z ⟶ Y}
    (h : J.refinement L t u f g) : J.read.agrees L.read t u f g := by
  obtain ⟨H,w,c,d,F,G,hF,hG⟩ := h
  exact ⟨H.read w,c,d,F,G,hF,hG⟩

end Projected

structure TreeAtlas (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) where
  allowed : ∀ {X : Site}, Projected p s X → Prop
  cover : ∀ {X : Site} (u : space X ⟶ A) (D : Distance m),
    ∃ P : Sieve X, P ∈ etaleTopology X ∧ ∀ {Y : Site} (f : Y ⟶ X), P f →
      ∃ (Z : Site) (L : Projected p s Z) (g : Y ⟶ Z) (t : L.read.Point),
        allowed L ∧ L.read.patch.geometric D L.pole ∧
          send g ≫ L.read.projection t = send f ≫ u
  common : ∀ {X Y Z : Site} (L : Projected p s X) (H : Projected p s Y)
      (t : L.read.Point) (u : H.read.Point) (f : Z ⟶ X) (g : Z ⟶ Y),
    allowed L → allowed H →
      send f ≫ L.read.projection t = send g ≫ H.read.projection u →
        ∃ P : Sieve Z, P ∈ etaleTopology Z ∧
          ∀ {T : Site} (k : T ⟶ Z), P k → L.refinement H t u (k ≫ f) (k ≫ g)

namespace TreeAtlas

variable (C : TreeAtlas p s)

def geometric : Geometric p s where
  allowed L := ∃ J, C.allowed J ∧ L = J.read
  enough u D := by
    obtain ⟨P,hP,k⟩ := C.cover u D
    refine ⟨P,hP,?_⟩
    intro Y f hf
    obtain ⟨Z,L,g,t,hL,e,v⟩ := k f hf
    exact ⟨Z,L.read,g,t,⟨L,hL,rfl⟩,e,v⟩
  refinable L H t u f g hl hh e := by
    obtain ⟨J,hJ,rfl⟩ := hl
    obtain ⟨M,hM,rfl⟩ := hh
    obtain ⟨P,hP,k⟩ := C.common J M t u f g hJ hM e
    exact ⟨P,hP,fun d hd => J.agrees M (k d hd)⟩

def comparison : Comparison m p := C.geometric.comparison

theorem marked (h : s none ≫ p = 𝟙 B) : C.comparison.Marked s := C.geometric.marked h

end TreeAtlas

end Contraction
end LeanK6.Divisibility.RootAlgebra.Ratios
end
