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
public import LeanK6.LinkInvariants.Embeddings.Polygon

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open LeanK6.Statements.Links
open scoped Classical

variable [NeZero n] {v : C → Fin n → E3} [Finite C]

structure Sweep (p : Polygon v) (es : List (Event (Vertex C n))) : Prop where
  trace : Trace (cycle C n) (xCoord v) (yCoord v) (zCoord v) es
  depth : ∀ e ∈ es, StrictDepth (cycle C n) (yCoord v) (zCoord v) e
  entry : ∀ i, ∃! e, Entry (cycle C n) (yCoord v) es i e
  plain : ∀ {A : Type} (color : C → A),
    Realizes (cycle C n) (xCoord v) (yCoord v) (zCoord v) (along n color) es [] []
      (p.plainDiagram color)
  twist : ∀ {A : Type} (color : C → A) (w : C → ℤ),
    Twisted (cycle C n) (xCoord v) (yCoord v) (zCoord v) (along n color) (offsets n w)
      es [] [] (p.adjust color w) (p.log color w)

variable {p : Polygon v} {es : List (Event (Vertex C n))}

theorem Sweep.of_trace (p : Polygon v) (T : Trace (cycle C n) (xCoord v) (yCoord v) (zCoord v) es) :
    Sweep p es :=
  ⟨T,T.strictDepth p.disjoint,T.entry p.regular p.short,
    fun color => diagram_realizes p.regular p.short (along_cycle n color) T,
    fun color w => corrected_realizes p.regular p.short (zCoord v) (along_cycle n color)
      (offsets n w) T⟩

theorem Sweep.unique {fs} (a : Sweep p es) (b : Sweep p fs) : es = fs :=
  a.trace.determined b.trace p.regular p.short

theorem Polygon.sweep (p : Polygon v) : ∃! es, Sweep p es := by
  obtain ⟨es,T⟩ := scan p.regular p.short (zCoord v)
  have a := Sweep.of_trace p T
  exact ⟨es,a,fun _ b => b.unique a⟩

def Polygon.events (p : Polygon v) : List (Event (Vertex C n)) :=
  p.sweep.exists.choose

theorem Polygon.swept (p : Polygon v) : Sweep p p.events :=
  p.sweep.exists.choose_spec

theorem Polygon.events_empty [IsEmpty C] (p : Polygon v) : p.events = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  rcases (p.swept.trace.sound e he).critical with ⟨i,_⟩|⟨i,_⟩ <;> exact isEmptyElim i.1

theorem Polygon.plain_empty [IsEmpty C] (p : Polygon v) {A : Type} (color : C → A) :
    p.plain color = FramedLink.none A :=
  framedDiagram_empty p.regular p.short (zCoord v) (along_cycle n color)

theorem Polygon.link_empty [IsEmpty C] (p : Polygon v) {A : Type} (color : C → A) (w : C → ℤ) :
    p.link color w = FramedLink.none A := by
  have e : w = 0 := funext fun c => isEmptyElim c
  rw [e,p.link_zero,p.plain_empty]

section ComponentLabels
variable {I : Type} [Finite I] {u : I → Fin n → E3}

theorem Polygon.component_writhe (p : Polygon u) (w : I → ℤ) (c : I) :
    colorWrithe c (p.link id w) =
      scanWrithe (cycle I n) (yCoord u) (fun i => decide (i.1 = c)) p.events + w c :=
  geometric_correction p.regular p.short (zCoord u) (along_cycle n id)
    p.swept.trace (firstEdge_section I n) w c

theorem Polygon.component_injective (p : Polygon u) : Function.Injective (p.link id) :=
  prescribed_injective p.regular p.short (zCoord u) (along_cycle n id) (firstEdge_section I n)

theorem Polygon.component_target (p : Polygon u) (target : I → ℤ) :
    ∃! w : I → ℤ, Framing.forget (p.link id w) = Framing.forget (p.plain id) ∧
      ∀ c, colorWrithe c (p.link id w) = target c :=
  prescribe_absolute p.regular p.short (zCoord u) (along_cycle n id) (firstEdge_section I n) target

end ComponentLabels

end LeanK6.Divisibility.Spatial
end

