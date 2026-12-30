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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationCell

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

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

theorem open_lift (j : space Z ⟶ A) [IsOpenImmersion j.left]
    (u : space Y ⟶ A) (h : Set.range u.left ⊆ Set.range j.left) :
    ∃ g : Y ⟶ Z, u = send g ≫ j := by
  obtain ⟨v,e⟩ := factor_open j u h
  obtain ⟨g,rfl⟩ := send_surjective v
  exact ⟨g,e.symm⟩

def lifting (J : Set (Cell F G)) (u : space Y ⟶ A) : Sieve Y where
  arrows := fun {Z} f => ∃ c ∈ J, ∃ g : Z ⟶ c.T, send f ≫ u = send g ≫ c.u
  downward_closed := by
    rintro Z W f ⟨c,h,g,k⟩ r
    exact ⟨c,h,r ≫ g,by rw [send_comp,send_comp,Category.assoc,k,Category.assoc]⟩

theorem lifting_cover (J : Set (Cell F G)) (u : space Y ⟶ A)
    (h : ∀ t, ∃ c ∈ J, u.left t ∈ Set.range c.u.left) :
    lifting J u ∈ etaleTopology Y := by
  apply covers_etale
  intro q hq
  obtain ⟨c,hc,e⟩ := h (⟨q,hq⟩ : PrimeSpectrum Y.unop)
  have k := c.u.left.isOpenMap.isOpen_range.preimage u.left.continuous
  obtain ⟨Z,f,hf,l,r,hr,v⟩ := neighborhood (X:=Y) k q hq e
  obtain ⟨g,t⟩ := open_lift c.u (send f ≫ u) (by
    rintro _ ⟨w,rfl⟩
    exact hf ⟨w,rfl⟩)
  exact ⟨Z,f,⟨c,hc,g,t⟩,l,r,hr,v⟩

variable (p) in
def toBase (u : space Y ⟶ A) := AlongMap.target p u

theorem toBase_eq (p : A ⟶ space X) (u : space Y ⟶ A) : send (toBase p u) = u ≫ p :=
  (AlongMap.toPoint p u).property.symm

theorem toBase_restrict (p : A ⟶ space X) (u : space Y ⟶ A) (g : Z ⟶ Y) :
    toBase p (send g ≫ u) = g ≫ toBase p u := by
  apply send_injective
  rw [toBase_eq,send_comp,toBase_eq,Category.assoc]

theorem toBase_apply (p : A ⟶ space X) (u : space Y ⟶ A) (g : Z ⟶ Y) (a : X.unop) :
    (toBase p (send g ≫ u)).unop.hom a = g.unop.hom ((toBase p u).unop.hom a) := by
  rw [toBase_restrict]
  rfl

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
