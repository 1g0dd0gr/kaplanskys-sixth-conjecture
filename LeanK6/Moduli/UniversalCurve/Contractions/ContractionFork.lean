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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionComponents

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

variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
variable {D E : Distance m} {d e : Data m R} {T : Tree m}
namespace FromData

theorem extend_fork (T : Tree m) {i j : Fin m} (h : i ≠ j) (k : Fin m) :
    ∃ l, (l = j ∨ l = k) ∧ i ≠ l ∧ T.join i j ⊆ T.join i l ∧ k ∈ T.join i l := by
  by_cases g : i = k
  · exact ⟨j,.inl rfl,h,Finset.Subset.refl _,g ▸ (T.fork h).left⟩
  have a := T.fork h
  have b := T.fork g
  rcases T.nested a.vertex b.vertex a.left b.left with f|f
  · exact ⟨k,.inr rfl,g,f,b.right⟩
  exact ⟨j,.inl rfl,h,Finset.Subset.refl _,f b.right⟩

theorem four (T : Tree m) (D E : Distance m) :
    ∃ l, D.a ≠ l ∧ (l = D.b ∨ l = E.a ∨ l = E.b) ∧
      D.b ∈ T.join D.a l ∧ E.a ∈ T.join D.a l ∧ E.b ∈ T.join D.a l := by
  obtain ⟨k,hk,gk,ik,ek⟩ := extend_fork T D.ne E.a
  obtain ⟨l,hl,gl,il,el⟩ := extend_fork T gk E.b
  refine ⟨l,gl,?_,il (ik (T.fork D.ne).right),il ek,el⟩
  rcases hl with rfl|rfl
  · exact hk.imp_right Or.inl
  exact .inr (.inr rfl)

def coordinate (p : Data.Moving d) (D : Distance m) : Homogeneous R :=
  Components.coordinate p D.ne

def axis (d : Data m R) (D : Distance m) : Axis R D where
  val k := coordinate (Data.Moving.marked d k) D
  zero := d.zero _ _
  one := d.one D.ne
  apex := rfl

theorem axis_congr (h : d.Rel e) (D : Distance m) (k : Option (Fin m)) :
    ((axis d D).val k).Agree ((axis e D).val k) :=
  Data.Moving.Match.mark h k D.ne

theorem axis_push (d : Data m R) (D : Distance m) (f : R →+* S) :
    (axis d D).push f = axis (d.push f) D := by
  have e : ∀ k, ((axis d D).val k).push f = (axis (d.push f) D).val k := by
    intro k
    cases k with
    | none =>
      simp only [axis,coordinate,Components.coordinate,Data.Moving.marked,Homogeneous.push,
        map_one,map_zero]
    | some => rfl
  simp only [axis,Axis.push] at e ⊢
  congr 1
  exact funext e

end FromData

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
