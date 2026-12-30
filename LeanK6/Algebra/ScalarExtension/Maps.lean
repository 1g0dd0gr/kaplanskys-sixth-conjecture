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

public import LeanK6.Algebra.ScalarExtension.Action

/-! # Scalar extension of comparison maps and trivalent morphisms -/
@[expose] public section
noncomputable section
namespace LeanK6.ChangeField
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Structure LeanK6.Flag.TensorSlots
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra send
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 170000

variable {k E H J ι : Type} [Field k] [Field E] [Fintype ι] [DecidableEq ι]
    [Ring H] [HopfAlgebra k H] [Ring J] [HopfAlgebra E J]
    {t : Table ι} {b : Basis ι k H} {c : Basis ι E J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode E (A := J)))
    (φ : k →+* E) (h : φ ∘ read b = read c) {X Y Z : Letter.{0} t (read b)}

local notation "s" => send φ h

theorem to_tensor {f : Matrix (tensor b hb X Y).V Z.V k} (hf : f ∈ Maps Z (tensor b hb X Y)) :
    f.map φ ∈ Maps (s Z) (tensor c hc (s X) (s Y)) := by
  constructor
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.1 i)
    rw [Matrix.map_mul,Matrix.map_mul,tensor_R hb hc φ h X Y] at he
    exact he
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.2 i)
    rw [Matrix.map_mul,Matrix.map_mul,tensor_A hb hc φ h X Y] at he
    exact he

theorem from_tensor {f : Matrix Z.V (tensor b hb X Y).V k} (hf : f ∈ Maps (tensor b hb X Y) Z) :
    f.map φ ∈ Maps (tensor c hc (s X) (s Y)) (s Z) := by
  constructor
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.1 i)
    rw [Matrix.map_mul,Matrix.map_mul,tensor_R hb hc φ h X Y] at he
    exact he
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.2 i)
    rw [Matrix.map_mul,Matrix.map_mul,tensor_A hb hc φ h X Y] at he
    exact he

theorem to_unit {f : Matrix (unit b hb).V Z.V k} (hf : f ∈ Maps Z (unit b hb)) :
    f.map φ ∈ Maps (s Z) (unit c hc) := by
  constructor
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.1 i)
    rw [Matrix.map_mul,Matrix.map_mul,unit_R hb hc φ h] at he
    exact he
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.2 i)
    rw [Matrix.map_mul,Matrix.map_mul,unit_A hb hc φ h] at he
    exact he

theorem from_unit {f : Matrix Z.V (unit b hb).V k} (hf : f ∈ Maps (unit b hb) Z) :
    f.map φ ∈ Maps (unit c hc) (s Z) := by
  constructor
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.1 i)
    rw [Matrix.map_mul,Matrix.map_mul,unit_R hb hc φ h] at he
    exact he
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.2 i)
    rw [Matrix.map_mul,Matrix.map_mul,unit_A hb hc φ h] at he
    exact he

def unitIso (q : Iso Z (unit b hb)) : Iso (s Z) (unit c hc) where
  f := q.f.map φ
  g := q.g.map φ
  hf := to_unit hb hc φ h q.hf
  hg := from_unit hb hc φ h q.hg
  fg := (sendIso φ h q).fg
  gf := (sendIso φ h q).gf

theorem to_dual {f : Matrix (dual b hb hs X).V Z.V k} (hf : f ∈ Maps Z (dual b hb hs X)) :
    f.map φ ∈ Maps (s Z) (dual c hc hs' (s X)) := by
  constructor
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.1 i)
    rw [Matrix.map_mul,Matrix.map_mul,dual_R hb hc hs hs' φ h X] at he
    exact he
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.2 i)
    rw [Matrix.map_mul,Matrix.map_mul,dual_A hb hc hs hs' φ h X] at he
    exact he

theorem from_dual {f : Matrix Z.V (dual b hb hs X).V k} (hf : f ∈ Maps (dual b hb hs X) Z) :
    f.map φ ∈ Maps (dual c hc hs' (s X)) (s Z) := by
  constructor
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.1 i)
    rw [Matrix.map_mul,Matrix.map_mul,dual_R hb hc hs hs' φ h X] at he
    exact he
  · intro i
    have he := congrArg (fun M => M.map φ) (hf.2 i)
    rw [Matrix.map_mul,Matrix.map_mul,dual_A hb hc hs hs' φ h X] at he
    exact he

def dualIso (q : Iso Z (dual b hb hs X)) : Iso (s Z) (dual c hc hs' (s X)) where
  f := q.f.map φ
  g := q.g.map φ
  hf := to_dual hb hc hs hs' φ h q.hf
  hg := from_dual hb hc hs hs' φ h q.hg
  fg := (sendIso φ h q).fg
  gf := (sendIso φ h q).gf

end LeanK6.ChangeField
