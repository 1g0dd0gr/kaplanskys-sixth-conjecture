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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionLocal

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

structure Grid (m : ℕ) (R : Type) [CommRing R] where
  axis : ∀ D : Distance m, Axis R D
  common : ∀ D E, (axis D).LocalRelation (axis E)

namespace Grid

variable (G : Grid m R)

def point (i k j : Fin m) : Homogeneous R :=
  if h : i ≠ j then (G.axis ⟨i,j,h⟩).val k else Homogeneous.affine 0

theorem point_of_ne (h : i ≠ j) (k : Fin m) :
    G.point i k j = (G.axis ⟨i,j,h⟩).val k := by simp [point,h]

theorem point_self (i k : Fin m) : G.point i k i = Homogeneous.affine 0 :=
  by simp [point]

def data : Data m R where
  num i k j := (G.point i k j).num
  den i k j := (G.point i k j).den
  coprime i k j := (G.point i k j).coprime
  diag i k := by rw [G.point_self]; rfl
  zero i j := by
    by_cases h : i = j
    · rw [h,G.point_self]; rfl
    rw [G.point_of_ne h]
    exact (G.axis ⟨i,j,h⟩).zero
  one {i j} h := by
    rw [G.point_of_ne h]
    exact (G.axis ⟨i,j,h⟩).one
  reciprocal {i j k} h g := by
    rw [G.point_of_ne h,G.point_of_ne g]
    exact (G.common ⟨i,j,h⟩ ⟨i,k,g⟩).reciprocal rfl
  flip {i j} h k := by
    rw [G.point_of_ne h,G.point_of_ne h.symm]
    exact (G.common ⟨i,j,h⟩ ⟨j,i,h.symm⟩ k).swap
  chain {i j a} h g k := by
    rw [G.point_of_ne h,G.point_of_ne h,G.point_of_ne g]
    exact (G.common ⟨i,j,h⟩ ⟨i,a,g⟩ k).chain rfl

theorem transport (H : Grid m S) (f : R →+* S)
    (e : ∀ D k, ((G.axis D).val k |>.push f).Agree ((H.axis D).val k)) :
    (G.data.push f).Rel H.data := by
  intro i k j
  simp only [Data.push,data]
  by_cases h : i = j
  · simp only [h,point_self,Homogeneous.affine,map_zero,zero_mul]
  rw [G.point_of_ne h,H.point_of_ne h]
  exact e ⟨i,j,h⟩ k

theorem rel (H : Grid m R)
    (e : ∀ D k, ((G.axis D).val k).Agree ((H.axis D).val k)) : G.data.Rel H.data :=
  G.transport H (RingHom.id R) e

structure Extra where
  val : Distance m → Homogeneous R
  common : ∀ D E, (G.axis D).LocalLink (G.axis E) (val D) (val E)

end Grid

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
