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

public import LeanK6.TensorNorms.CompatibleBases.Shift
public import LeanK6.TensorNorms.SimpleObjects.Package

/-! # The four kinds of short trees in the structural tuple -/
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
variable {T G} (z : S → ℕ → (PadicAlgCl p)ˣ) (D : T.Good N G) (hN : N ≠ 0)
namespace Balanced
include D

abbrev three (a c d : S) : W S := .tensor (.atom a) (product c d)

theorem L (a c d e : S) (i : T.rules.Left a c d e) :
    T.Balanced G z (.atom e) (three a c d) (fun n => (T.tri G z n).L a c d e i) := by
  obtain ⟨r,j,l⟩ := i
  have h := comp D
    (of_equal (z := z) (D.assoc (.atom a) (.atom c) (.atom d)).bound
      (fun _ => by simp only [charge,mul_assoc]))
    (comp D (tensor D (of_up z a c r j) (ident D (.atom d))) (of_up z r d e l))
  exact h.congr fun _ => perm_mul_mat _ _

theorem R (a c d e : S) (i : T.rules.Right a c d e) :
    T.Balanced G z (.atom e) (three a c d) (fun n => (T.tri G z n).R a c d e i) := by
  obtain ⟨r,j,l⟩ := i
  exact comp D (tensor D (ident D (.atom a)) (of_up z c d r j)) (of_up z a r e l)

include hN in
theorem Q (a c d e : S) (i : T.rules.Left a c d e) :
    T.Balanced G z (three a c d) (.atom e) (fun n => (T.tri G z n).Q a c d e i) := by
  obtain ⟨r,j,l⟩ := i
  have h := comp D (comp D (of_down D hN z r d e l)
      (tensor D (of_down D hN z a c r j) (ident D (.atom d))))
    (of_equal (D.assocInv (.atom a) (.atom c) (.atom d)).bound
      (fun _ => by simp only [charge,mul_assoc]))
  exact h.congr fun _ => mul_perm_mat _ _

include hN in
theorem P (a c d e : S) (i : T.rules.Right a c d e) :
    T.Balanced G z (three a c d) (.atom e) (fun n => (T.tri G z n).P a c d e i) := by
  obtain ⟨r,j,l⟩ := i
  exact comp D (of_down D hN z a r e l) (tensor D (ident D (.atom a)) (of_down D hN z c d r j))

theorem over (a c : S) :
    T.Balanced G z (product a c) (product c a) (fun _ => T.tags.over a c) :=
  of_equal (D.braid _ _).bound (fun _ => mul_comm _ _)

theorem under (a c : S) :
    T.Balanced G z (product c a) (product a c) (fun _ => T.tags.under a c) :=
  of_equal (D.unbraid _ _).bound (fun _ => mul_comm _ _)

variable {z} (hz : T.Weights G z)
include hz

theorem up (m : Mark S) :
    T.Balanced G z (.atom (T.shape.label m).2.2)
      (product (T.shape.label m).1 (T.shape.label m).2.1) (fun _ => T.tags.up m) := by
  cases m with
  | left a =>
    exact comp D (tensor D hz.unit_pair.2 (ident D (.atom a)))
      (of_equal (D.lunitInv (.atom a)).bound (fun _ => by simp [charge] <;> rfl))
  | right a =>
    exact comp D (tensor D (ident D (.atom a)) hz.unit_pair.2)
      (of_equal (D.runitInv (.atom a)).bound (fun _ => by simp [charge] <;> rfl))
  | cup a =>
    exact comp D (comp D (tensor D (ident D (.atom a)) (hz.dual_pair a).2)
      (of_equal (D.cupLeft (.atom a)).bound (fun _ => by simp [charge]))) hz.unit_pair.1
  | opposite a =>
    exact comp D (comp D (tensor D (hz.dual_pair a).2 (ident D (.atom a)))
      (of_equal (D.cup (.atom a)).bound (fun _ => by simp [charge]))) hz.unit_pair.1

theorem down (m : Mark S) :
    T.Balanced G z (product (T.shape.label m).1 (T.shape.label m).2.1)
      (.atom (T.shape.label m).2.2) (fun _ => T.tags.down m) := by
  cases m with
  | left a =>
    exact comp D (of_equal (D.lunit (.atom a)).bound (fun _ => by simp [charge]))
      (tensor D hz.unit_pair.1 (ident D (.atom a)))
  | right a =>
    exact comp D (of_equal (D.runit (.atom a)).bound (fun _ => by simp [charge]))
      (tensor D (ident D (.atom a)) hz.unit_pair.1)
  | cup a =>
    exact comp D (comp D hz.unit_pair.2
      (of_equal (D.cap (.atom a)).bound (fun _ => by simp [charge])))
      (tensor D (ident D (.atom a)) (hz.dual_pair a).1)
  | opposite a =>
    exact comp D (comp D hz.unit_pair.2
      (of_equal (D.capLeft (.atom a)).bound (fun _ => by simp [charge])))
      (tensor D (hz.dual_pair a).1 (ident D (.atom a)))

end Balanced
end LeanK6.Simple.Data
