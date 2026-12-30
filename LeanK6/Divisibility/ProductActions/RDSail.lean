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

public import LeanK6.Divisibility.ProductActions.RDPort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker Matrix
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}




open LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.PartialTrace
local notation "K" => Local p
variable (X W : Tag be hbe) (Y : Tag b hb) (P : X.V ≃ Y.V × Y.V)

variable {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
    (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)
    {M : Forgotten be hbe} (carry : Cover.Carries be hbe Q A M)
    (q : Matrix ι W.V (Local p)) (j : Matrix W.V ι (Local p))
    (hq : LeanK6.Flag.TensorSlots.State.good W.act (surface b hb) q) (hj : LeanK6.Flag.TensorSlots.State.good (surface b hb) W.act j)


variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)

include R in
theorem gather (a : Q.Cell γ Y.form) (d₀ : ℝ) (hd : ν p ((N:K)^2) ≤ d₀)
    {U : Tag be hbe} {F : Matrix ((Y.V × Y.V) × W.V) U.V K}
    (hF : (Cover.assign be hbe A U.form).Allows Q (track be hbe W Y A) 0 F) :
    (Cover.assign be hbe A U.form).Allows Q
      (track be hbe W (basic (hb:=hb) γ a.1) A)
      ↑(-d₀) (((splitter γ Y Q a) ⊗ₖ (1 : Matrix W.V W.V K)) * F) := by
  have s := split_price be (he:=he) R γ Y d₀ hd a
  have w := (Cover.assign be hbe A W.form).identity be R
  have e := Cover.Allows.tensor be hbe s w
  rw [add_zero] at e
  have d' := Cover.Allows.comp be e hF
  rw [add_zero] at d'
  exact d'

open LeanK6.TraceBounds.Center
theorem carve (Q : Central b hb N) :
    packet Y q = ∑ a : Q.Cell γ Y.form,
      packet (basic (hb:=hb) γ a.1) q *
        ((splitter γ Y Q a) ⊗ₖ (1 : Matrix W.V W.V K)) := by
  exact packet_carve Y (fun a : Q.Cell γ Y.form => basic (hb:=hb) γ a.1)
    (Center.col (γ.actF Y.obj) (Q.cuts γ Y.form))
    (Center.row (γ.actF Y.obj) (Q.cuts γ Y.form)) (fun a => (Q.col_mem γ Y.form a).1)
    (Center.total _ _) q

/-- The packet identity for a resolution of the identity by simple summands, with column
matrices c, row matrices r and section q. -/
def PacketResolution : Prop :=
  ∀ {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
    (Y₀ : Tag b hb) (S : I → Tag b hb)
    (c : ∀ a, Matrix Y₀.V (S a).V K) (r : ∀ a, Matrix (S a).V Y₀.V K),
    (∀ a, c a ∈ arrows (S a).act Y₀.act) →
    (∀ a, r a ∈ arrows Y₀.act (S a).act) →
    (∑ a, c a * r a = 1) →
    ∀ (q : Matrix ι D K),
      packet Y₀ q = ∑ a, packet (S a) q * (((c a)ᵀ ⊗ₖ r a) ⊗ₖ (1 : Matrix D D K))

theorem packet_resolution_original : PacketResolution (b:=b) (hb:=hb) := by
  intro I D hI hD hD' Y₀ S c r hc _ total q
  exact packet_carve Y₀ S c r hc total q

theorem carve_of_resolution (Q : Central b hb N)
    (hpacket : PacketResolution (b:=b) (hb:=hb)) :
    packet Y q = ∑ a : Q.Cell γ Y.form,
      packet (basic (hb:=hb) γ a.1) q *
        ((splitter γ Y Q a) ⊗ₖ (1 : Matrix W.V W.V K)) := by
  exact hpacket Y (fun a : Q.Cell γ Y.form => basic (hb:=hb) γ a.1)
    (Center.col (γ.actF Y.obj) (Q.cuts γ Y.form))
    (Center.row (γ.actF Y.obj) (Q.cuts γ Y.form))
    (fun a => (Q.col_mem γ Y.form a).1) (fun a => (Q.row_mem γ Y.form a).1)
    (Center.total _ _) q

include R in
theorem ship_of_carve (c d₀ : ℝ) (hd : ν p ((N:K)^2) ≤ d₀)
    (hc : ∀ i : Fin n, Grounded be hbe W (basic (hb:=hb) γ i) (Q:=Q) A q j M c)
    {U : Tag be hbe} {F : Matrix ((Y.V × Y.V) × W.V) U.V K}
    (hF : (Cover.assign be hbe A U.form).Allows Q (track be hbe W Y A) 0 F)
    (hcarve : packet Y q = ∑ a : Q.Cell γ Y.form,
      packet (basic (hb:=hb) γ a.1) q *
        ((splitter γ Y Q a) ⊗ₖ (1 : Matrix W.V W.V K))) :
    Bound M U W (j * (packet Y q * F)) (c + -d₀ : ℝ) := by
  rw [hcarve,Matrix.sum_mul,Matrix.mul_sum,WithTop.coe_add]
  refine Finset.sum_induction _ (fun F => Bound M U W F (↑c + ↑(-d₀))) (fun _ _ => Bound.add) (Bound.zero M U W _) (fun a _ => ?_)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact hc a.1 U _ _ (gather be hbe W Y R A γ a d₀ hd hF)


include R in
/-- For a general table, the bounds on the basic summands give the bound
c − d₀ on the composite with the projection. -/
theorem ship (c d₀ : ℝ) (hd : ν p ((N:K)^2) ≤ d₀)
    (hc : ∀ i : Fin n, Grounded be hbe W (basic (hb:=hb) γ i) (Q:=Q) A q j M c)
    {U : Tag be hbe} {F : Matrix ((Y.V × Y.V) × W.V) U.V K}
    (hF : (Cover.assign be hbe A U.form).Allows Q (track be hbe W Y A) 0 F) :
    Bound M U W (j * (packet Y q * F)) (c + -d₀ : ℝ) := by
  exact ship_of_carve be hbe W Y R A q j γ c d₀ hd hc hF (carve be hbe W Y q γ Q)

end LeanK6.TraceBounds.Stage

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}




open LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.PartialTrace
local notation "K" => Local p
variable (X W : Tag be hbe) (Y : Tag b hb) (P : X.V ≃ Y.V × Y.V)

variable {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
    (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)
    {M : Forgotten be hbe} (carry : Cover.Carries be hbe Q A M)
    (q : Matrix ι W.V (Local p)) (j : Matrix W.V ι (Local p))
    (hq : LeanK6.Flag.TensorSlots.State.good W.act (surface b hb) q) (hj : LeanK6.Flag.TensorSlots.State.good (surface b hb) W.act j)


variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)

include hq hj carry in
omit [∀ (i : Fin n), NeZero (d i)] in
theorem anchored : ∃ c : ℝ, ∀ i : Fin n,
    Grounded be hbe W (basic (hb:=hb) γ i) (Q:=Q) A q j M c := by
  choose r hr using fun i : Fin n =>
    grounded be hbe W (basic (hb:=hb) γ i) A carry q j hq hj
  obtain ⟨c,hc⟩ := (Set.finite_range r).bddBelow
  exact ⟨c,fun i U F a h => (hr i U F a h).weaken
    (add_le_add_left (WithTop.coe_le_coe.mpr (hc (Set.mem_range_self i))) _)⟩

end LeanK6.TraceBounds.Stage
