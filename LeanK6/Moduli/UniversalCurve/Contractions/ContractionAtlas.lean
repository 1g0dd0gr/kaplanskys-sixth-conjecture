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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionAuxiliary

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

namespace Auxiliary

variable {C : Auxiliary p s}

theorem allows.linked {u : space X ⟶ A} {D E : Distance m} {x : Axis X.unop D}
    {y : Axis X.unop E} {w z : Homogeneous X.unop}
    (h : C.allows u x w) (g : C.allows u y z) : x.LocalLink y w z := by
  obtain ⟨Y,L,f,t,a,hL,hl,rfl,rfl⟩ := h
  obtain ⟨Z,H,k,v,b,hH,hh,rfl,rfl⟩ := g
  obtain ⟨P,hP,e⟩ := C.refinable L H t v f k hL hH (hl.trans hh.symm)
  intro i j q
  apply Frame.Transport.unique_scalar hP
  intro T d hd
  have hc : Patch.Common (P:=L.atPoint t) (Q:=H.atPoint v) L.pole H.pole
      (d ≫ f).unop.hom.toRingHom (d ≫ k).unop.hom.toRingHom := e d hd
  exact q d.unop.hom.toRingHom (hc.linked a b)

variable (C)

theorem finite_cover (u : space X ⟶ A) (I : Finset (Distance m)) :
    ∃ P : Sieve X, P ∈ etaleTopology X ∧
      ∀ {Y : Site} (f : Y ⟶ X), P f → ∀ D ∈ I,
        ∃ (x : Axis Y.unop D) (t : Homogeneous Y.unop), C.allows (send f ≫ u) x t := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨⊤,etaleTopology.top_mem X,fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert D I _ ih =>
    obtain ⟨P,hP,l⟩ := ih
    obtain ⟨Q,hQ,k⟩ := C.enough u D
    refine ⟨P ⊓ Q,etaleTopology.intersection_covering hP hQ,?_⟩
    intro Y f hf E hE
    rcases Finset.mem_insert.mp hE with rfl|hE
    · obtain ⟨Z,L,g,t,hL,a,e⟩ := k f hf.2
      exact ⟨_,_,Z,L,g,t,a,hL,e,rfl,rfl⟩
    exact l f hf.1 E hE

def system : System p s where
  allows := C.allows
  pull := fun h f => h.pull f
  mark := fun h i => h.mark i
  linked := fun h g => h.linked g
  enough {X} u := by
    let : Finite (Distance m) := Finite.of_injective (fun D => (D.a,D.b))
      (by rintro ⟨a,b,h⟩ ⟨x,y,g⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl,rfl⟩ := e; rfl)
    let := Fintype.ofFinite (Distance m)
    obtain ⟨P,hP,e⟩ := C.finite_cover u Finset.univ
    exact ⟨P,hP,fun f h D => e f h D (Finset.mem_univ D)⟩

def comparison : Comparison m p := C.system.comparison

theorem marked (h : s none ≫ p = 𝟙 B) : C.comparison.Marked s := C.system.marked h

end Auxiliary

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
