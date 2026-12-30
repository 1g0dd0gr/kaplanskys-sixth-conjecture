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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.Model

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

variable {e : Data m R} {u : Data.Moving e}

theorem same_num (g : p.Match u) (ne : i ≠ j) :
    IsUnit (p.num i j) ↔ IsUnit (u.num i j) := by
  obtain ⟨a,h,_⟩ := Data.proportional (p.coprime ne) (u.coprime ne) (g ne)
  rw [h,IsUnit.mul_iff,and_iff_right a.isUnit]

theorem same_den (g : p.Match u) (ne : i ≠ j) :
    IsUnit (p.den i j) ↔ IsUnit (u.den i j) := by
  obtain ⟨a,_,h⟩ := Data.proportional (p.coprime ne) (u.coprime ne) (g ne)
  rw [h,IsUnit.mul_iff,and_iff_right a.isUnit]

theorem same_gap (g : p.Match u) (ne : i ≠ j) :
    IsUnit (gap p i j) ↔ IsUnit (gap u i j) := by
  obtain ⟨a,h,l⟩ := Data.proportional (p.coprime ne) (u.coprime ne) (g ne)
  rw [gap,gap,h,l,← mul_sub,IsUnit.mul_iff,and_iff_right a.isUnit]

theorem same_wedge (h : d.Rel e) (g : p.Match u) (ne : i ≠ j) (k : Fin m) :
    IsUnit (wedge p i j k) ↔ IsUnit (wedge u i j k) := by
  obtain ⟨a,v,w⟩ := Data.proportional (p.coprime ne) (u.coprime ne) (g ne)
  obtain ⟨b,r,l⟩ := h.scale i k j
  have t : wedge u i j k = (a.val * b.val) * wedge p i j k := by
    rw [wedge,wedge,v,w,r,l]
    ring
  rw [t,IsUnit.mul_iff,and_iff_right (a.isUnit.mul b.isUnit)]

theorem test_transfer (hm : 2 ≤ m) (h : d.Rel e) (g : p.Match u) (k : d.Fits T)
    (q : Slot T) : IsUnit (test hm p q) ↔ IsUnit (test hm u q) := by
  cases q with
  | input i =>
    let A := T.marking hm (some i)
    rw [test,test,inputTest,inputTest,IsUnit.mul_iff,IsUnit.mul_iff,IsUnit.prod_iff,IsUnit.prod_iff]
    exact and_congr (same_den g A.ne)
      (forall_congr' fun j => forall_congr' fun _ => same_gap g j.property)
  | output =>
    let A := T.marking hm none
    rw [test,test,outputTest,outputTest,IsUnit.mul_iff,IsUnit.mul_iff,IsUnit.prod_iff,IsUnit.prod_iff]
    exact and_congr (same_num g A.ne)
      (forall_congr' fun j => forall_congr' fun _ => same_wedge h g A.ne j)
  | node N =>
    let C := Seam.ofTree k N
    simp only [test,nodeTest,IsUnit.mul_iff,IsUnit.prod_iff]
    exact and_congr (and_congr (same_den g C.ik) (same_num g C.ij))
      (and_congr (forall_congr' fun j => forall_congr' fun _ => same_gap g (C.outside j.property))
        (forall_congr' fun j => forall_congr' fun _ => same_wedge h g C.ij j))

theorem opening_transfer (hm : 2 ≤ m) (h : d.Rel e) (g : p.Match u) (q : Slot T) :
    IsUnit (opening hm p q) ↔ IsUnit (opening hm u q) := by
  rw [opening_iff,opening_iff]
  exact ⟨fun a => ⟨a.1.transfer h,(test_transfer hm h g a.1 q).mp a.2⟩,
    fun a => ⟨a.1.transfer h.symm,(test_transfer hm h.symm g.symm a.1 q).mp a.2⟩⟩

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
