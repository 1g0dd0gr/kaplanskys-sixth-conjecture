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

public import LeanK6.TensorNorms.CompatibleBases.Values
public import LeanK6.InvariantTensors.StructureConstants.Closed
public import LeanK6.InvariantTensors.StructureConstants.Extend

/-! # Passing to the limit in the six families of structural matrices -/
@[expose] public section
noncomputable section
namespace LeanK6.Tower
open LeanK6.GroundField LeanK6.Ultra LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.Rigidity LeanK6.Structure LeanK6.Fusion Filter
set_option maxHeartbeats 150000

variable {p : ℕ} [Fact p.Prime] {S : Type} [Fintype S] [DecidableEq S]
    {D : Shape S} {F : Rules S}
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

local notation "k" => PadicAlgCl p

structure BoundedEntries (x : ℕ → D.Entry F → k) : Prop where
  forward : ∀ a b c d j i, Bdd fun n => (D.assoc F (x n)).m a b c d j i
  backward : ∀ a b c d i j, Bdd fun n => (D.assoc F (x n)).inv a b c d i j
  over : ∀ a b c i j, Bdd fun n => D.crossing F (x n) a b c i j
  under : ∀ a b c i j, Bdd fun n => D.uncrossing F (x n) a b c i j
  up : ∀ m i, Bdd fun n => D.inclusion F (x n) m i
  down : ∀ m i, Bdd fun n => D.projection F (x n) m i

variable {x : ℕ → D.Entry F → PadicAlgCl p}

theorem BoundedEntries.all (h : BoundedEntries (p := p) (D := D) (F := F) x) (l : D.Entry F) :
    Bdd (p := p) fun n => x n l := by
  suffices Bdd (fun n => D.encode F (D.decode F (x n)) l) by
    simpa only [D.encode_decode] using this
  obtain ⟨s,i,j⟩ := l
  cases s with
  | assoc a b c d e f r =>
    cases r
    · exact h.forward a b c d ⟨f,(two F.n (b,c,f) (a,f,d)).symm i⟩
        ⟨e,(two F.n (a,b,e) (e,c,d)).symm j⟩
    · exact h.backward a b c d ⟨e,(two F.n (a,b,e) (e,c,d)).symm i⟩
        ⟨f,(two F.n (b,c,f) (a,f,d)).symm j⟩
  | braid a b c r =>
    cases r
    · exact h.over a b c ((single F.n (b,a,c)).symm i) ((single F.n (a,b,c)).symm j)
    · exact h.under a b c ((single F.n (a,b,c)).symm i) ((single F.n (b,a,c)).symm j)
  | marked m r =>
    cases r
    · exact h.up m ((single F.n (D.label m)).symm i)
    · exact h.down m ((single F.n (D.label m)).symm j)

theorem limit_display {A : Tags D V k} {T : Trivalent F V k} {w : D.Entry F → k}
    (hw : Display A T w) (hn : ∀ m, D.bubble F w m ≠ 0)
    (h : BoundedEntries (p := p) (D := D) (F := F) x)
    (hc : ∀ n, ∃ g, IsGauge F.n g ∧ transformed F.n D.src D.tgt w g = x n) :
    ∃ g, ∃ hg : IsGauge F.n g, ∃ y : D.Entry F → Local p,
      Display (A.extend (base k)) ((extendTrivalent (base k) T).rebase g hg) y ∧
      ∀ i, Lim (fun n => x n i) (y i) := by
  let z : D.Entry F → bounded k := fun i => ⟨fun n => x n i,h.all i⟩
  obtain ⟨g,hg,he⟩ := D.limiting_basis F T w hw.assoc hn z (Eventually.of_forall hc)
  refine ⟨g,hg,reduce k ∘ z,?_,fun i => (h.all i).lim⟩
  rw [← he]
  exact (hw.extend (base k)).move g hg

end LeanK6.Tower
