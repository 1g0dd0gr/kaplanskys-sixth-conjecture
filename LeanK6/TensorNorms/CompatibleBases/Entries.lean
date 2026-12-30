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

public import LeanK6.TensorNorms.CompatibleBases.Short
public import LeanK6.TensorNorms.CompatibleBases.Model
public import LeanK6.TensorNorms.CompatibleBases.Duals

/-! # Bounded structure constants and a single limiting change of basis -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p


open LeanK6.Structure
open LeanK6.Ultra LeanK6.Fusion LeanK6.Rigidity

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

variable {T G z} (D : T.Good N G) (hN : N ≠ 0) (hz : T.Weights G z)

open Balanced in
include D hN hz in
theorem bounded_entries : BoundedEntries (p := p) (D := T.shape) (F := T.rules) (T.entries G z) := by
  constructor
  · intro a c d e j i
    exact Balanced.scalar D (Balanced.comp D (Balanced.P z D hN a c d e j) (Balanced.L z D a c d e i))
      (fun n => (T.displays_n G z n).forward a c d e j i)
  · intro a c d e i j
    exact Balanced.scalar D (Balanced.comp D (Balanced.Q z D hN a c d e i) (Balanced.R z D a c d e j))
      (fun n => (T.displays_n G z n).assoc.dual a c d e i j)
  · intro a c d i j
    exact Balanced.scalar D (Balanced.comp D (Balanced.of_down D hN z c a d i) (Balanced.comp D (Balanced.over z D a c) (Balanced.of_up z a c d j)))
      (fun n => (T.displays_n G z n).over a c d i j)
  · intro a c d i j
    exact Balanced.scalar D (Balanced.comp D (Balanced.of_down D hN z a c d i) (Balanced.comp D (Balanced.under z D a c) (Balanced.of_up z c a d j)))
      (fun n => (T.displays_n G z n).under a c d i j)
  · intro m i
    let l := T.shape.label m
    exact Balanced.scalar D (Balanced.comp D (Balanced.of_down D hN z l.1 l.2.1 l.2.2 i) (Balanced.up D hz m))
      (fun n => (T.displays_n G z n).up m i)
  · intro m i
    let l := T.shape.label m
    exact Balanced.scalar D (Balanced.comp D (Balanced.down D hz m) (Balanced.of_up z l.1 l.2.1 l.2.2 i))
      (fun n => (T.displays_n G z n).down m i)

/-- Closedness of the marked orbit realizes the limit of the bounded tuples by a single
change of trivalent bases over the extension field. -/
theorem native_limit_display (T : Data b hb hs S) {w : ℕ → T.shape.Entry T.rules → k}
    (hw : Display T.tags T.trivalent T.tuple)
    (h : BoundedEntries (p := p) (D := T.shape) (F := T.rules) w)
    (hc : ∀ n, ∃ g, IsGauge T.rules.n g ∧ transformed T.rules.n T.shape.src T.shape.tgt T.tuple g = w n) :
    ∃ g, ∃ hg : IsGauge T.rules.n g, ∃ y : T.shape.Entry T.rules → Local p,
      Display (T.tags.extend (base k)) ((extendTrivalent (base k) T.trivalent).rebase g hg) y ∧
      ∀ i, Lim (fun n => w n i) (y i) := by
  let z : T.shape.Entry T.rules → bounded k := fun i => ⟨fun n => w n i,h.all i⟩
  obtain ⟨g,hg,he⟩ := LeanK6.Closure.limit_change_of_basis_of_closed T.rules.n T.shape.src T.shape.tgt T.tuple
    T.native_same_orbit_by_marked_dimension z (Eventually.of_forall hc)
  refine ⟨g,hg,reduce k ∘ z,?_,fun i => (h.all i).lim⟩
  rw [← he]
  exact (hw.extend (base k)).move g hg

variable (T N)

theorem model (hn : N ≠ 0) (h : AllContractions (b := b) (hb := hb) hs N) :
    Nonempty (T.Model N) := by
  obtain ⟨G,D⟩ := T.finite_stages N h
  obtain ⟨z,hz⟩ := weights D hn
  obtain ⟨g,hg,y,hd,hl⟩ := T.native_limit_display T.displays (bounded_entries D hn hz)
    (fun n => ⟨_,T.gauge_valid (T.selected G z n),rfl⟩)
  exact ⟨⟨hn,G,D,z,hz,g,hg,y,hd,hl⟩⟩

end LeanK6.Simple.Data
