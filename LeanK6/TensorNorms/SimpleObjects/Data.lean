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

public import LeanK6.TensorNorms.SimpleObjects.Columns
public import LeanK6.TensorNorms.SimpleObjects.Adjunction
public import LeanK6.TensorNorms.SimpleObjects.Concrete
public import LeanK6.InvariantTensors.FusionRules.Trivalent

/-! # The fusion rules and trivalent spaces of the given central letters -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
open LeanK6.Flag.TensorSlots LeanK6.Fusion LeanK6.Rigidity

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (S : Type) [Fintype S]

/-- Fix representatives of simple objects, including the unit. The
inclusions in a tensor product are not part of the finite input tuple. -/
structure Data where
  legal : Legal b hb hs
  L : S → Letter.{0} t (read b)
  family : Family L
  e : S
  unit_eq : L e = unit b hb
  decomp : ∀ a c, Decomp L (tensor b hb (L a) (L c))

theorem data_of_legal [CharZero K] [IsAlgClosed K] (h : Legal b hb hs) :
    ∃ n, Nonempty (Data b hb hs (Fin n)) := by
  obtain ⟨n,L,e,hL,he⟩ := central_simples b hb hs
  exact ⟨n,⟨⟨h,L,hL,e,he,fun a c => Classical.choice (hL.split _)⟩⟩⟩

namespace Data
variable {b hb hs S} [DecidableEq S] (T : Data b hb hs S)

abbrev V (a : S) : Type := (T.L a).V

instance fin (a : S) : Fintype (T.V a) := (T.L a).fin
instance dec (a : S) : DecidableEq (T.V a) := (T.L a).dec

def d (a : S) := Fintype.card (T.V a)
def n (l : Label S) := (T.decomp l.1 l.2.1).n l.2.2

theorem pos (a : S) : 0 < T.d a := Fintype.card_pos_iff.mpr (T.family.pos a)

variable [CharZero K]

theorem tensor_dim (a c : S) :
    (∑ e, T.n (a,c,e) * T.d e) = T.d a * T.d c := by
  refine Eq.trans (T.decomp a c).dimension ?_
  exact Fintype.card_prod (T.V a) (T.V c)

theorem dual_dim (a c : S) :
    (∑ e, T.n (a,e,c) * T.d e) = T.d a * T.d c := by
  let U := tensor b hb (dual b hb hs (T.L a)) (T.L c)
  let Y := Classical.choice (T.family.split U)
  have hm (e : S) : T.n (a,e,c) = Y.n e := by
    rw [n,(T.decomp a e).mult_col T.family c,Y.mult_row T.family e]
    exact (Legal.adjunction T.legal (T.L a) (T.L e) (T.L c)).finrank_eq
  simp only [hm]
  refine Eq.trans Y.dimension ?_
  exact Fintype.card_prod (T.V a) (T.V c)

def rules : Rules S where
  d := T.d
  n := T.n
  pos := T.pos
  tensor := T.tensor_dim
  dual := T.dual_dim

def trivalent : Trivalent T.rules T.V K where
  card _ := rfl
  u a c e := (T.decomp a c).u e
  p a c e := (T.decomp a c).p e
  dual a c e := (T.decomp a c).dual e
  disjoint a c e f h := (T.decomp a c).disjoint T.family e f h
  complete a c := (T.decomp a c).complete
  rscalar a c e i j :=
    T.family.schur a _ (Legal.second_mem T.legal (T.L a) (T.L a) (T.L c) _
      (Maps.comp ((T.decomp a c).hu e i) ((T.decomp a c).hp e j)))
  lscalar a c e i j :=
    T.family.schur c _ (Legal.first_mem T.legal (T.L c) (T.L c) (T.L a) _
      (Maps.comp ((T.decomp a c).hu e i) ((T.decomp a c).hp e j)))
  lzero a c c' e h i j :=
    T.family.off c' c (Ne.symm h) _ (Legal.first_mem T.legal (T.L c') (T.L c) (T.L a) _
      (Maps.comp ((T.decomp a c).hu e i) ((T.decomp a c').hp e j)))

end Data
end LeanK6.Simple
