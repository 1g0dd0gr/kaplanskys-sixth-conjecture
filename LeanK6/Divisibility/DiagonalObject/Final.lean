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

public import LeanK6.Divisibility.DiagonalObject.Reduction
public import LeanK6.Divisibility.DiagonalObject.Bridge
public import LeanK6.Divisibility.ProductActions.ExteriorInput
public import LeanK6.Divisibility.ProductActions.ExteriorSeparate
public import LeanK6.Divisibility.ProductActions.RDBoard

public section

/-! # Coordinates on a central word and its dual tensor product -/

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Center
open LeanK6.Ultra LeanK6.LocalBridge LeanK6.PartialTrace
set_option maxHeartbeats 650000
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H : Type}
  [Ring H] [HopfAlgebra (Local p) H]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
  (f : WordFrame b hb)

namespace WordFrame

@[expose] def tag (f : WordFrame b hb) : Tag b hb :=
  ⟨{ V := Coord d f.m, R := f.R, A := f.A, compatible := f.yd },.atom _⟩

@[expose] def diagTag (f : WordFrame b hb) : Tag b hb :=
  (tag f |>.contra f.invol).prod (tag f)

omit [∀ (i : Fin n), NeZero (d i)] in
theorem diag_mat :
    (diagTag f).act.mat = uAction f.m (read b) := by
  have am {U V : Action (matrixTable d) (Local p) (Coord d f.m)}
      (h : U.mat = V.mat) : U = V := by
    rcases U with ⟨u,_,_⟩
    rcases V with ⟨v,_,_⟩
    change u = v at h
    subst v
    rfl
  have e : f.R = actionOnBlocks (Local p) d f.m := am f.mat
  change ((dual b hb f.R).tensor (read_valid b hb) f.R).mat = _
  rw [e]
  exact word_eq b hb f.m

end WordFrame

end LeanK6.TraceBounds.Stage
