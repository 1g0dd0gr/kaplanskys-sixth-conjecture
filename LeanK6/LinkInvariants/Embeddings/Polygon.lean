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
public import LeanK6.LinkInvariants.Embeddings.Projection
public import LeanK6.LinkInvariants.GeneralPosition.GeometricWrithe

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open LeanK6.Statements.Links

variable {A : Type} [NeZero n]

structure Polygon (v : C → Fin n → E3) : Prop where
  count : 3 ≤ n
  regular : Regular (xCoord v) (yCoord v)
  embedded : Embedded (fun c => polygonFin (v c))

def along (n : ℕ) (color : C → A) (i : Vertex C n) : A := color i.1

theorem along_cycle (n : ℕ) [NeZero n] (color : C → A) :
    ∀ i, along n color (cycle C n i) = along n color i := fun _ => rfl

def firstEdge (n : ℕ) [NeZero n] (c : C) : Vertex C n := (c,0)

def offsets (n : ℕ) [NeZero n] (w : C → ℤ) : Vertex C n → ℤ :=
  marked Prod.fst (firstEdge n) w

theorem firstEdge_section (C : Type*) (n : ℕ) [NeZero n] :
    Function.RightInverse (firstEdge n : C → Vertex C n) Prod.fst :=
  fun _ => rfl

theorem offsets_first (w : C → ℤ) (c : C) : offsets n w (c,0) = w c :=
  marked_at (firstEdge_section C n) w c

theorem offsets_other (w : C → ℤ) (c : C) {j : Fin n} (hj : j ≠ 0) : offsets n w (c,j) = 0 :=
  marked_off w (fun eq => hj (congrArg Prod.snd eq.symm))

namespace Polygon

variable {v : C → Fin n → E3} (p : Polygon v)

include p in
theorem short : NoShort (cycle C n) := cycle_noShort C p.count

include p in
theorem disjoint : InteriorsDisjoint (cycle C n) (xCoord v) (yCoord v) (zCoord v) :=
  interiors_disjoint p.embedded

include p in
theorem projected (c : C) : Framing.ProjectedRegular (v c) :=
  xyRegular.projected p.regular p.count c

include p in
theorem direction (c : C) : Framing.RegularDirection (Framing.roundedDirection (v c)) :=
  (p.projected c).direction

variable [Finite C] (color : C → A)

def plainDiagram : Tangle A .empty .empty :=
  diagram p.regular p.short (zCoord v) (along_cycle n color)

def plain : FramedLink A := Quot.mk Isotopic (p.plainDiagram color)

def adjust (w : C → ℤ) : Tangle A .empty .empty :=
  correctedDiagram p.regular p.short (zCoord v) (along_cycle n color) (offsets n w)

def link (w : C → ℤ) : FramedLink A := Quot.mk Isotopic (p.adjust color w)

def log (w : C → ℤ) : List (Vertex C n × Bool) :=
  correctionRecord p.regular p.short (zCoord v) (along_cycle n color) (offsets n w)

theorem same (w : C → ℤ) : Framing.Same (p.adjust color w) (p.plainDiagram color) :=
  corrected_same p.regular p.short (zCoord v) (along_cycle n color) (offsets n w)

theorem forget (w : C → ℤ) : Framing.forget (p.link color w) = Framing.forget (p.plain color) :=
  Framing.same_iff.mpr (p.same color w)

theorem adjust_zero : p.adjust color 0 = p.plainDiagram color :=
  prescribed_zero p.regular p.short (zCoord v) (along_cycle n color) Prod.fst (firstEdge n)

theorem link_zero : p.link color 0 = p.plain color :=
  congrArg (Quot.mk Isotopic) (p.adjust_zero color)

theorem log_first (w : C → ℤ) (c : C) :
    onComponent id (c,0) (p.log color w) = curlSigns (w c) :=
  prescribed_edge p.regular p.short (zCoord v) (along_cycle n color) w (firstEdge_section C n) c

theorem log_other (w : C → ℤ) (c : C) {k : Fin n} (hk : k ≠ 0) :
    onComponent id (c,k) (p.log color w) = [] :=
  unmarked_edge p.regular p.short (zCoord v) (along_cycle n color) w
    (fun e => hk (congrArg Prod.snd e.symm))

theorem log_component (w : C → ℤ) (c : C) :
    onComponent Prod.fst c (p.log color w) = curlSigns (w c) :=
  prescribed_signs p.regular p.short (zCoord v) (along_cycle n color) (firstEdge_section C n) w c

theorem log_winding (w : C → ℤ) (c : C) :
    winding (onComponent Prod.fst c (p.log color w)) = w c := by
  rw [p.log_component,curlSigns_winding]

theorem log_length (w : C → ℤ) (c : C) :
    (onComponent Prod.fst c (p.log color w)).length = (w c).natAbs := by
  rw [p.log_component,curlSigns_length]

end Polygon

end LeanK6.Divisibility.Spatial
end

