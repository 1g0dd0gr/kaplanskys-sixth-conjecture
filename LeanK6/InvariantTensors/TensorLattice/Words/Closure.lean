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

public import LeanK6.InvariantTensors.TensorLattice.Words.Calculus

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


open TensorLattice (mem_lattice)
local notation "O" => integers p

variable (N : ℕ)

theorem large_comp (u v w : W S) :
    Eventually T N fun g =>
      ∀ a ∈ large T g v w, ∀ c ∈ large T g u v,
        compose (T.X u) (T.X v) (T.X w) a c ∈ large T g u w := by
  have h := Eventually.all fun i : (blocks T u).I => Eventually.all fun j : (blocks T v).I =>
    Eventually.all fun l : (blocks T w).I => comp_test T N
      ((blocks T u).part i) ((blocks T v).part j) ((blocks T w).part l)
  refine h.imp fun g hg a ha c hc => ?_
  apply (mem_large _ _ _ _ _).mpr
  intro i l
  rw [Blocks.block_comp _ (blocks T v)]
  exact Submodule.sum_mem _ fun j _ => hg i j l _
    ((mem_large _ _ _ _ _).mp ha j l) _ ((mem_large _ _ _ _ _).mp hc i j)

theorem large_tensor (u v w z : W S) :
    Eventually T N fun g =>
      ∀ a ∈ large T g u v, ∀ c ∈ large T g w z,
        tensorMap hb (T.X u) (T.X v) (T.X w) (T.X z) a c ∈
          large T g (u.tensor w) (v.tensor z) := by
  have h := Eventually.all fun i : (blocks T u).I => Eventually.all fun j : (blocks T v).I =>
    Eventually.all fun l : (blocks T w).I => Eventually.all fun r : (blocks T z).I =>
      tensor_test T N ((blocks T u).part i) ((blocks T v).part j)
        ((blocks T w).part l) ((blocks T z).part r)
  refine h.imp fun g hg a ha c hc => ?_
  rw [mem_large,blocks,blocks]
  rintro ⟨i,l⟩ ⟨j,r⟩
  rw [Blocks.block_tensor]
  exact hg i j l r _ ((mem_large _ _ _ _ _).mp ha i j) _ ((mem_large _ _ _ _ _).mp hc l r)

theorem large_pair (u v : W S) :
    Eventually T N fun g =>
      ∀ a ∈ large T g u v, ∀ c ∈ large T g v u, trace (c.val * a.val) ∈ O := by
  have h := Eventually.all fun i : (blocks T u).I => Eventually.all fun j : (blocks T v).I =>
    pair_test T N ((blocks T u).part i) ((blocks T v).part j)
  refine h.imp fun g hg a ha c hc => ?_
  rw [Blocks.trace_blocks (blocks T u) (blocks T v)]
  exact sum_mem fun i _ => sum_mem fun j _ => hg i j _
    ((mem_large _ _ _ _ _).mp ha i j) _ ((mem_large _ _ _ _ _).mp hc j i)

theorem large_inverse [DecidableEq S] (u v : W S) :
    Eventually T N fun g =>
      ∀ c : T.hom v u, (∀ a ∈ large T g u v, trace (c.val * a.val) ∈ O) →
        (N : k)^2 • c ∈ large T g v u := by
  have h := Eventually.all fun i : (blocks T u).I => Eventually.all fun j : (blocks T v).I =>
    inverse_test T N ((blocks T u).part i) ((blocks T v).part j)
  refine h.imp fun g hg c hc => ?_
  rw [mem_large]
  intro j i
  rw [map_smul]
  apply hg i j
  intro a ha
  rw [← Blocks.trace_insert]
  exact hc _ (large_insert T g u v i j a ha)

def lifts (G : ℕ → Stage T) : ℕ → T.Stage := fun n => expand T (G n)

theorem composition_ok : Robust T N fun G => T.composition (lifts T G) := by
  unfold Data.composition
  apply Robust.all
  intro u
  apply Robust.all
  intro v
  apply Robust.all
  intro w
  refine Robust.imp (large_comp T N u v w) fun G hG => hG.mono fun n hn i j => ?_
  exact (mem_lattice O _ _).mp (hn _ (vector_mem _ i) _ (vector_mem _ j))

theorem tensors_ok : Robust T N fun G => T.tensors (lifts T G) := by
  unfold Data.tensors
  apply Robust.all
  intro u
  apply Robust.all
  intro v
  apply Robust.all
  intro w
  apply Robust.all
  intro z
  refine Robust.imp (large_tensor T N u v w z) fun G hG => hG.mono fun n hn i j => ?_
  exact (mem_lattice O _ _).mp (hn _ (vector_mem _ i) _ (vector_mem _ j))

theorem pairs_ok : Robust T N fun G => T.pairs (lifts T G) := by
  unfold Data.pairs
  apply Robust.all
  intro u
  apply Robust.all
  intro v
  exact Robust.imp (large_pair T N u v) fun G hG => hG.mono fun n hn i j =>
    hn _ (vector_mem _ i) _ (vector_mem _ j)

theorem inverses_ok [DecidableEq S] : Robust T N fun G => T.inverses N (lifts T G) := by
  unfold Data.inverses
  apply Robust.all
  intro u
  apply Robust.all
  intro v
  refine Robust.imp (large_inverse T N u v) fun G hG => hG.mono fun n hn i j => ?_
  let A := T.basis (lifts T G n) u v
  let B := T.basis (lifts T G n) v u
  let c := (T.traceIso u v).symm (A.coord i)
  have hc : ∀ a ∈ large T (G n) u v, trace (c.val * a.val) ∈ O := by
    intro a ha
    rw [← T.traceIso_apply]
    unfold c
    rw [LinearEquiv.apply_symm_apply]
    exact (mem_lattice O A _).mp ha i
  have h := (mem_lattice O B _).mp (hn c hc) j
  change B.coord j ((N : k)^2 • c) ∈ O at h
  rw [map_smul,smul_eq_mul] at h
  exact h

end LeanK6.Divisibility.SimpleWords
