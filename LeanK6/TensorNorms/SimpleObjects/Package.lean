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

public import LeanK6.InvariantTensors.StructureConstants.Display
public import LeanK6.TensorNorms.SimpleObjects.Marked

/-! # The concrete structural tuple of the central simple representatives -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Fusion LeanK6.Rigidity LeanK6.Structure LeanK6.Flag.TensorSlots
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S)

def tags : Tags T.shape T.V K where
  over a c := cross (T.L a).A (T.L c).R
  under a c := inverseCross (T.L a).A (T.L c).R (antipode (read b))
  up := T.up
  down := T.down

theorem over_mem (a c : S) :
    T.tags.over a c ∈ Maps (T.pair a c) (T.pair c a) :=
  T.legal (.braid (.atom (T.L a)) (.atom (T.L c)))

theorem under_mem (a c : S) :
    T.tags.under a c ∈ Maps (T.pair c a) (T.pair a c) :=
  T.legal (.unbraid (.atom (T.L a)) (.atom (T.L c)))

variable [CharZero K]

def presentation : T.shape.Presentation T.rules K where
  M := T.associator
  B a c d := Matrix.of fun i j =>
    (T.trivalent.p c a d i * (T.tags.over a c * T.trivalent.u a c d j))
      (Decomp.point T.family d) (Decomp.point T.family d)
  B' a c d := Matrix.of fun i j =>
    (T.trivalent.p a c d i * (T.tags.under a c * T.trivalent.u c a d j))
      (Decomp.point T.family d) (Decomp.point T.family d)
  C m i := (P T.trivalent (T.shape.label m) i * T.tags.up m)
    (Decomp.point T.family (T.shape.label m).2.2) (Decomp.point T.family (T.shape.label m).2.2)
  E m i := (T.tags.down m * U T.trivalent (T.shape.label m) i)
    (Decomp.point T.family (T.shape.label m).2.2) (Decomp.point T.family (T.shape.label m).2.2)

def tuple : T.shape.Entry T.rules → K := T.shape.encode T.rules T.presentation

theorem displays : Display T.tags T.trivalent T.tuple := by
  have he : T.shape.decode T.rules T.tuple = T.presentation := T.shape.decode_encode _ _
  constructor
  · change T.trivalent.Fits (T.shape.decode T.rules T.tuple).M
    rw [he]
    exact T.fits
  · intro a c d i j
    change _ = (T.shape.decode T.rules T.tuple).B a c d i j • _
    rw [he]
    exact T.end_scalar d _ (Maps.comp ((T.decomp c a).hp d i)
      (Maps.comp (T.over_mem a c) ((T.decomp a c).hu d j)))
  · intro a c d i j
    change _ = (T.shape.decode T.rules T.tuple).B' a c d i j • _
    rw [he]
    exact T.end_scalar d _ (Maps.comp ((T.decomp a c).hp d i)
      (Maps.comp (T.under_mem a c) ((T.decomp c a).hu d j)))
  · intro m i
    change _ = (T.shape.decode T.rules T.tuple).C m i • _
    rw [he]
    exact T.end_scalar (T.shape.label m).2.2 _ (Maps.comp
      ((T.decomp (T.shape.label m).1 (T.shape.label m).2.1).hp _ i) (T.up_mem m))
  · intro m i
    change _ = (T.shape.decode T.rules T.tuple).E m i • _
    rw [he]
    exact T.end_scalar (T.shape.label m).2.2 _ (Maps.comp (T.down_mem m)
      ((T.decomp (T.shape.label m).1 (T.shape.label m).2.1).hu _ i))

theorem expand_up (m : Mark S) :
    (∑ i, T.shape.inclusion T.rules T.tuple m i • U T.trivalent (T.shape.label m) i) =
      T.tags.up m := by
  let l := T.shape.label m
  have h := congrArg Subtype.val ((T.decomp l.1 l.2.1).col_expand T.family l.2.2
    ⟨T.tags.up m,T.up_mem m⟩)
  rw [Submodule.coe_sum] at h
  change (∑ i, (T.shape.decode T.rules T.tuple).C m i • U T.trivalent l i) = _
  rw [tuple,T.shape.decode_encode]
  exact h

theorem bubble_value (m : Mark S) :
    T.shape.bubble T.rules T.tuple m = (T.loop m : K) := by
  have h : T.tags.down m * T.tags.up m = T.shape.bubble T.rules T.tuple m • 1 := by
    rw [← T.expand_up,Matrix.mul_sum,T.shape.bubble_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul,show T.tags.down m * U T.trivalent (T.shape.label m) i =
      T.shape.projection T.rules T.tuple m i • 1 from T.displays.down m i,
      smul_smul,mul_comm]
  rw [show T.tags.down m * T.tags.up m = (T.loop m : K) • 1 from T.loop_value m] at h
  let i := Decomp.point T.family (T.shape.label m).2.2
  simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using
    congrArg (fun M => M i i) h.symm

theorem bubble_ne (m : Mark S) : T.shape.bubble T.rules T.tuple m ≠ 0 := by
  rw [T.bubble_value]
  exact Nat.cast_ne_zero.mpr (T.loop_pos m).ne'

end LeanK6.Simple.Data
