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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionGrid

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

variable {R S : Type} [CommRing R] [CommRing S]
variable {m : ℕ} {D E : Distance m} {i j k : Fin m}

namespace Grid.Extra

variable {G : Grid m R} (u : G.Extra)

def point (i j : Fin m) : Homogeneous R :=
  if h : i ≠ j then u.val ⟨i,j,h⟩ else Homogeneous.affine 0

theorem point_of_ne (h : i ≠ j) : u.point i j = u.val ⟨i,j,h⟩ := by simp [point,h]

def moving : Data.Moving G.data where
  num i j := (u.point i j).num
  den i j := (u.point i j).den
  coprime _ := (u.point _ _).coprime
  swap {i j} h := by
    rw [u.point_of_ne h,u.point_of_ne h.symm]
    exact (u.common ⟨i,j,h⟩ ⟨j,i,h.symm⟩).swap
  incidence {i j a} h g := by
    simp only [data,G.point_of_ne h,u.point_of_ne h,u.point_of_ne g]
    exact (u.common ⟨i,j,h⟩ ⟨i,a,g⟩).chain rfl

theorem transport {H : Grid m S} (v : H.Extra) (f : R →+* S)
    (e : ∀ D, ((u.val D).push f).Agree (v.val D)) :
    (u.moving.push f).Match v.moving := by
  intro i j h
  simp only [Data.Moving.push,moving,u.point_of_ne h,v.point_of_ne h]
  exact e ⟨i,j,h⟩

theorem match_of_agree {H : Grid m R} (v : H.Extra)
    (e : ∀ D, (u.val D).Agree (v.val D)) : u.moving.Match v.moving :=
  u.transport v (RingHom.id R) e

theorem marked (k : Option (Fin m)) (H : Grid m R)
    (e : ∀ D, (u.val D).Agree ((H.axis D).val k)) :
    u.moving.Match (Data.Moving.marked H.data k) := by
  intro i j h
  cases k with
  | some k =>
    simp only [Data.Moving.marked,moving,data,H.point_of_ne h,u.point_of_ne h]
    exact e ⟨i,j,h⟩
  | none =>
    simp only [Data.Moving.marked,moving,u.point_of_ne h]
    exact (e ⟨i,j,h⟩).trans
      (((H.axis ⟨i,j,h⟩).val none).agree_infinity.mpr (H.axis _).apex)

end Grid.Extra

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
