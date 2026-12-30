/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The finite list of endpoint morphisms in §7.2.
-/
module
public import LeanK6.Divisibility.TraceEstimates.Norms
public import LeanK6.Divisibility.ProductActions.RDSail
public import LeanK6.Divisibility.ProductActions.ExteriorTags

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center LeanK6.TraceBounds.Plank
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
  {n : ℕ} {d : Fin n → ℕ}
  {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {N : ℕ} {Q : Central b hb N}

local notation "K" => Local p

variable (be : Basis (BlockIx d × BlockIx d) (Local p) E)
    (hbe : Fits be (times (matrixTable d) (matrixTable d)))
    {he : read be = grid (read b) (cop (read b))}
    (W : Tag be hbe) (Y : Tag b hb)

/-- The presentation of X_(F Y) W is the tensor product of the
prescribed pair and the presentation of W. No cost is lost. -/
theorem displayed_cost {M : Forgotten be hbe}
    {A : ∀ U : Letter.{0} (times (matrixTable d) (matrixTable d)) (read be),
      Cover hb hs he U}
    (carry : Cover.Carries be hbe Q A M) {U : Tag be hbe}
    {F : Matrix ((Y.V × Y.V) × W.V) U.V K} {r : WithTop ℝ}
    (hF : (Cover.assign be hbe A U.form).Allows Q (track be hbe W Y A) r F) :
    Bound M U ((tagPad be hbe hs he Y).prod W) F r := by
  apply carry
  change (Cover.assign be hbe A U.form).Allows Q
    ((Cover.assign be hbe A (tagPad be hbe hs he Y).form).tensor be hbe
      (Cover.assign be hbe A W.form)) r F
  rw [assign_tagPad]
  exact hF

variable (q : Matrix (BlockIx d) W.V (Local p)) (j : Matrix W.V (BlockIx d) (Local p))
  (hq : Flag.TensorSlots.State.good W.act (surface b hb) q)
  (hj : Flag.TensorSlots.State.good (surface b hb) W.act j)

include hq hj in
/-- Choose the lower bound for all the simple endpoints before choosing
the tensor power or its orthonormal columns. -/
theorem fixed_endpoints (M : Forgotten be hbe) {l : ℕ} (Y : Fin l → Tag b hb) :
    ∃ c : ℝ, ∀ i, Bound M ((tagPad be hbe hs he (Y i)).prod W) W
      (j * packet (Y i) q) c := by
  choose r hr using fun i => packet_finite be hbe W (Y i) q j hq hj M hs he
  obtain ⟨c,hc⟩ := (Set.finite_range r).bddBelow
  exact ⟨c,fun i => (hr i).weaken (WithTop.coe_le_coe.mpr (hc (Set.mem_range_self i)))⟩

end LeanK6.Divisibility
