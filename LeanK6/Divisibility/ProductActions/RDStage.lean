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

public import LeanK6.Divisibility.ProductActions.RDSail
public import LeanK6.Divisibility.ProductActions.CurtainSection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Flag.TensorSlots LeanK6.PartialTrace
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}

theorem partial_bound {M : Forgotten b hb} (X W : Tag b hb)
    {B : Type} [Fintype B] [DecidableEq B] (q : Matrix B W.V (Local p))
    (i : Matrix W.V B (Local p)) (F : X.V → Matrix B B (Local p))
    (ht : State.good X.act (Tag.unit b hb).act (Matrix.of fun (_ : Unit) x => ptr F x))
    (estimate : ∀ (n : ℕ) (hA : i * front X W (State.op F) q n ∈
      arrows (X.prod (seq X W n)).act W.act),
      M.gauge (X.prod (seq X W n)).form W.form ⟨_,hA⟩ ≤
      (n+1) • M.gauge X.form (Tag.unit b hb).form ⟨_,ht⟩)
    (lo : ∃ c : ℝ, ∀ n, Bound M (X.prod (seq X W n)) W
      (i * front X W (State.op F) q n) c) :
    Bound M X (Tag.unit b hb) (Matrix.of fun (_ : Unit) x => ptr F x) 0 := by
  obtain ⟨c,hc⟩ := lo
  let a (n : ℕ) := M.gauge (X.prod (seq X W n)).form W.form
    ⟨i * front X W (State.op F) q n,(hc n).choose⟩
  refine ⟨ht, nonnegative_of_bounded a _ ?_ ⟨c,fun n => (hc n).choose_spec⟩⟩
  intro n
  exact estimate n (hc n).choose

end LeanK6.TraceBounds.Stage
