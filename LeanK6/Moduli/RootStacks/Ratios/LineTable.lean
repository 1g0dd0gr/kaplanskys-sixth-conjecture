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

public import LeanK6.Moduli.RootStacks.Ratios.LinePower

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable {P : Sieve S}

structure Table (m : ℕ) {S : Site} (P : Sieve S) where
  value : ∀ {T : Site} (f : T ⟶ S), P f → Index m → T.unop
  transition : ∀ {T U : Site} (f : T ⟶ S), P f → (U ⟶ T) → Index m → U.unopˣ

namespace Table

@[ext] theorem ext {x y : Table m P}
    (a : ∀ {T : Site} (f : T ⟶ S) (h : P f) (k : Index m), x.value f h k = y.value f h k)
    (b : ∀ {T U : Site} (f : T ⟶ S) (h : P f) (g : U ⟶ T) (k : Index m),
      x.transition f h g k = y.transition f h g k) : x = y := by
  cases x
  cases y
  congr
  · exact funext fun _ => funext fun f => funext fun h => funext (a f h)
  · exact funext fun _ => funext fun _ => funext fun f => funext fun h => funext fun g =>
      funext (b f h g)

structure Valid (x : Table m P) : Prop where
  mark : ∀ {T : Site} (f : T ⟶ S) (h : P f) i, x.value f h (.inl i) = 0
  sections : ∀ {T U : Site} (f : T ⟶ S) (h : P f) (g : U ⟶ T) k,
    (x.transition f h g k : U.unop) * x.value (g ≫ f) (P.downward_closed h g) k =
      g.unop.hom (x.value f h k)
  id : ∀ {T : Site} (f : T ⟶ S) (h : P f) k, x.transition f h (𝟙 T) k = 1
  comp : ∀ {T U V : Site} (f : T ⟶ S) (h : P f) (g : U ⟶ T) (l : V ⟶ U) k,
    Units.map l.unop.hom.toMonoidHom (x.transition f h g k) *
      x.transition (g ≫ f) (P.downward_closed h g) l k = x.transition f h (l ≫ g) k

def build (x : Table m P) (e : x.Valid) (c : P ∈ etaleTopology S) : Bundle m S where
  domain := P
  cover := c
  obj f h := point (x.value f h)
  change f h g := by
    refine Arrow.mk (x.transition f h g) ?_
    intro k
    rw [coord_pull,coord_point _ (e.mark _ _),coord_point _ (e.mark _ _),e.sections]
  self f h := by apply hom_ext; exact e.id f h
  cocycle f h g l := by apply hom_ext; exact e.comp f h g l

end Table

namespace Rule
variable {A : Atlas} (F : Rule A m) (X : Section A S)

def tabulate : Table m X.domain where
  value f h := F.coord (X.obj f h)
  transition f h g := F.weight (X.change f h g)

theorem valid : (F.tabulate X).Valid where
  mark f h := F.mark (X.obj f h)
  sections f h g k := (F.sections (X.change f h g) k).trans (F.pull (X.obj f h) g k)
  id f h k := by change F.weight _ _ = _; rw [X.self,F.id]
  comp f h g l k := by
    dsimp only [tabulate]
    rw [← F.push,← F.comp,X.cocycle]

theorem build_tabulate : (F.tabulate X).build (F.valid X) X.cover = F.obj X := rfl

end Rule
end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
