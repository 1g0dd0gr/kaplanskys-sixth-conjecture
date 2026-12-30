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

public import LeanK6.InvariantTensors.StructureConstants.Mark
public import LeanK6.InvariantTensors.StructureConstants.Scalar

/-! # The common scalar changes on the entire marked orbit closure -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.Rigidity.Rules LeanK6.IntegralTensors.Orbit LeanK6.Closure

variable {S k : Type} [Fintype S] [Field k] (D : Shape S) (F : Rules S)

def Preserves (z : S → kˣ) : Prop :=
  z D.unit = 1 ∧ ∀ a, z a * z (D.dual a) = 1

theorem mark_factor (z : S → kˣ) (h : D.Preserves z) (m : Mark S) :
    ratio z (D.label m) = 1 := by
  cases m with
  | left a => simp [label,ratio,h.1]
  | right a => simp [label,ratio,h.1]
  | cup a => simp [label,ratio,h.1,h.2 a]
  | opposite a => simp [label,ratio,h.1,mul_comm _ (z a),h.2 a]

theorem balanced (z : S → kˣ) (h : D.Preserves z) (j : Symbol S) :
    factor z (D.tgt j) = factor z (D.src j) := by
  cases j with
  | assoc a b c d e f r =>
    cases r <;> simp [tgt,src,ratio,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  | braid a b c r => cases r <;> simp [src,tgt,ratio,mul_comm]
  | marked m r => cases r <;> simp [src,tgt,D.mark_factor z h]

theorem scalar_iff (x y : D.Entry F → k) (h : OnClosure F.n D.src D.tgt x y)
    (hm : ∀ m, D.bubble F x m ≠ 0) (z : S → kˣ) :
    transformed F.n D.src D.tgt y (F.scalar z) = y ↔ D.Preserves z := by
  refine ⟨fun hz => ?_,fun h' => F.scalar_fixed _ _ _ _ (D.balanced z h')⟩
  have he (m : Mark S) : ratio z (D.label m) = 1 := by
    simpa only [src,tgt,factor_cons,factor_nil,mul_one] using
      F.factor_eq D.src D.tgt y z hz _ (D.mark_survives F x y h m (hm m))
  have hu : z D.unit = 1 := by
    simpa [label,ratio] using he (.left D.unit)
  exact ⟨hu,fun a => by simpa [label,ratio,hu] using he (.cup a)⟩

theorem common (x y : D.Entry F → k) (h : OnClosure F.n D.src D.tgt x y)
    (hm : ∀ m, D.bubble F x m ≠ 0) (z : S → kˣ)
    (hy : transformed F.n D.src D.tgt y (F.scalar z) = y) :
    transformed F.n D.src D.tgt x (F.scalar z) = x :=
  F.scalar_fixed _ _ _ _ (D.balanced z ((D.scalar_iff F x y h hm z).mp hy))

end LeanK6.Structure.Shape
