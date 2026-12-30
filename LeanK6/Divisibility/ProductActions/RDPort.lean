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

public import LeanK6.Divisibility.ProductActions.RDDeck
public import LeanK6.Divisibility.ProductActions.RDCarve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
    
def tagPad (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (he : read be = grid (read b) (cop (read b))) (Y : Tag b hb) : Tag be hbe :=
  ⟨_,Tile.display be hbe hs he (Tile.pad hs Y.form)⟩

theorem assign_tagPad :
    Cover.assign be hbe A (tagPad be hbe hs he Y).form = Tile.flat be hs he Y.form :=
  Cover.assign_display be hbe A (Tile.pad hs Y.form)

theorem pad_feed : LeanK6.Flag.TensorSlots.State.good ((tagPad be hbe hs he Y).act.tensor (read_valid be hbe)
    (surface b hb)) (surface b hb) (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y.act)) := by
  exact Plank.feed b hb Y.act he (read_valid be hbe) (tagPad be hbe hs he Y).act
    (fun _ _ => rfl)

theorem pad_trace : LeanK6.Flag.TensorSlots.State.good (tagPad be hbe hs he Y).act (Tag.unit be hbe).act
    (Matrix.of fun (_ : Unit) x => ptr (orbit (read b) Y.act) x) := by
  exact Plank.drain b hb Y.act he (tagPad be hbe hs he Y).act (fun _ _ => rfl)
    hs (Tag.unit be hbe).act (fun a c => by
      change (counit (read be) (a,c) • (1 : Matrix Unit Unit K)) () () = _
      simp)

theorem fwd (hP : (Cover.assign be hbe A X.form).Allows Q
    (Tile.flat be hs he Y.form) 0 (perm K P)) :
    LeanK6.Flag.TensorSlots.State.good (X.act.tensor (read_valid be hbe) (surface b hb))
      (surface b hb) (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P)) ∧
    LeanK6.Flag.TensorSlots.State.good X.act (Tag.unit be hbe).act
      (Matrix.of fun (_ : Unit) x => ptr (orbit (read b) Y.act ∘ P) x) := by
  have hf : perm K P ∈ arrows X.act (tagPad be hbe hs he Y).act :=
    (Cover.Allows.arrow be hP).1
  rw [op_perm]
  erw [ptr_perm (orbit (read b) Y.act) P]
  exact ⟨arrows.comp (pad_feed be hbe Y (hs:=hs) (he:=he))
    (arrows.tensor (read_valid be hbe) hf (arrows.ident _)),
    arrows.comp (pad_trace be hbe Y (hs:=hs) (he:=he)) hf⟩

include hq hj in
theorem packet_finite (M : Forgotten be hbe) (hs : Function.Involutive
    (HopfAlgebra.antipode (Local p) (A := H))) (he : read be = grid (read b) (cop (read b))) :
    ∃ r : ℝ, Bound M ((tagPad be hbe hs he Y).prod W) W (j * packet Y q) r := by
  let T := (tagPad be hbe hs he Y).prod W
  have h : j * packet Y q ∈ arrows T.act W.act :=
    arrows.comp hj (arrows.comp (pad_feed be hbe Y (hs:=hs) (he:=he))
      (arrows.tensor (read_valid be hbe) (arrows.ident _) hq))
  suffices ∃ r : ℝ, (r : WithTop ℝ) ≤ M.gauge T.form W.form ⟨_,h⟩ by
    obtain ⟨r,hr⟩ := this
    exact ⟨r,h,hr⟩
  generalize M.gauge T.form W.form ⟨_,h⟩ = z
  induction z using WithTop.recTopCoe with
  | top => exact ⟨0,le_top⟩
  | coe a => exact ⟨a,le_rfl⟩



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
    

def track (W : Tag be hbe) (Y : Tag b hb)
    (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U) :
    Cover hb hs he ((tagPad be hbe hs he Y).prod W).obj :=
  (Tile.flat be hs he Y.form).tensor be hbe (Cover.assign be hbe A W.form)

def Grounded (M : Forgotten be hbe) (c : ℝ) : Prop :=
  ∀ (U : Tag be hbe) (F : Matrix ((Y.V × Y.V) × W.V) U.V K) (r : WithTop ℝ),
    (Cover.assign be hbe A U.form).Allows Q (track be hbe W Y A) r F →
      Bound M U W (j * packet Y q * F) (c+r)

include hq hj carry in
theorem grounded :
    ∃ c : ℝ, Grounded be hbe W Y (Q:=Q) A q j M c := by
  let T := (tagPad be hbe hs he Y).prod W
  obtain ⟨c,hc⟩ := packet_finite be hbe W Y q j hq hj M hs he
  obtain ⟨d,hd⟩ := Cover.Allows.finite be (Q:=Q) (track be hbe W Y A)
    (Cover.assign be hbe A T.form) (Maps.ident _)
  refine ⟨c+d,?_⟩
  intro U F r hf
  have h := Cover.Allows.comp be hd hf
  rw [Matrix.one_mul] at h
  have g : Bound M U T F (d+r) := carry U.form T.form _ F h
  rw [WithTop.coe_add,add_assoc]
  exact hc.trans g


end LeanK6.TraceBounds.Stage
