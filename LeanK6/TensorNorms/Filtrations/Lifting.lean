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

public import LeanK6.TensorNorms.Filtrations.Drive
public import LeanK6.TensorNorms.Filtrations.Closure

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Power.Half.Double.Faithful.letter
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.Layout.left
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
attribute [local instance] tpFinite
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {M : Forgotten b hb}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Faithful.letter b hb
local notation "𝒢" => (Form.atom (Faithful.letter b hb) : Form b hb (Faithful.letter b hb))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
local notation "nil₀" => Letter.empty b hb (read_valid b hb)
local notation "cc" => Cross.coord K

theorem start_left {F A : Type} [Field F] [Fintype A] [DecidableEq A]
    (x : Unit → F) (y : A → F) :
    relabel F (Equiv.punitProd A) (Cross.coord F Unit A (x ⊗ₜ[F] y)) = x () • y := by
  funext a
  exact Cross.coord_tmul x y () a

theorem start_right {F A : Type} [Field F] [Fintype A] [DecidableEq A]
    (x : A → F) (y : Unit → F) :
    relabel F (Equiv.prodPUnit A) (Cross.coord F A Unit (x ⊗ₜ[F] y)) = y () • x := by
  funext a
  exact (Cross.coord_tmul x y a ()).trans (mul_comm _ _)

include R in
def Ribbon.start (E : Regular.Pairings (matrixTable d) (read b)) (u : Form b hb U) (v : Form b hb V) :
    Scene M u v (M.initial E u v).stage where
  L := nil₀
  J := nil₀
  l := .unit
  r := .unit
  src := relabel K (Equiv.punitProd U.V)
  tgt := relabel K (Equiv.prodPUnit V.V)
  src_nat f l x := by
    change f (relabel K (Equiv.punitProd U.V) (cc Unit U.V (l ⊗ₜ[K] x))) = _
    exact ((congrArg f (start_left l x)).trans
      (map_smul f (l ()) x)).trans (start_left l (f x)).symm
  tgt_nat f x r := by
    change f (relabel K (Equiv.prodPUnit V.V) (cc V.V Unit (x ⊗ₜ[K] r))) = _
    exact ((congrArg f (start_right x r)).trans
      (map_smul f (r ()) x)).trans (start_right (f x) r).symm
  joint z := Support.rename_pair (R.lunit u).1 (R.lunit u).2 (R.runit v).1 (R.runit v).2 z
  ref z := (R.runit v).1.rename (R.runit v).2 z

end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
namespace Ribbon
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {M : Forgotten b hb}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Faithful.letter b hb
local notation "𝒢" => (Form.atom (Faithful.letter b hb) : Form b hb (Faithful.letter b hb))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
set_option synthInstance.maxSize 8192
variable (x : Form b hb X) (u : Form b hb P) (n : ℕ) (hn : 0 < n)
local notation "ln" => Layout.left b hb P
local notation "rn" => tail b hb hs P n
local notation "ρ₀" => capRate b hb hs P n
local notation "Z₁" => M.aux hs x u

include R hq balls full in
def trials (E : Regular.Pairings (matrixTable d) (read b)) :
    Trials Z₁ q (ν p) where
  c := M.C
  C := commonCost M.C M.C M.firstCost (M.secondCost E)
  nonneg := commonCost_nonneg _ _ _ _
  R n := capRate b hb hs P n
  positive n hn := capRate_pos (hb := hb) (hs := hs) n hn (actual_ne (P := P) hg)
  build n m hn _ := by
    let W := right hs u n m
    let D₀ := M.initial E (left u m) W
    have hp : Nonempty P.V := actual_ne (P := P) hg
    let : Nonempty (ln m).V := prefix_ne (hb := hb) hp m
    let : Nonempty (tail b hb hs P n m).V := suffix_ne (hb := hb) (hs := hs) n hn hp m
    have h := D₀.positive balls full
    have prog := R.drive C hq hg balls full x u n hn m (R.start E (left u m) W)
    exact ⟨_,h,D₀.close balls full,Program.walk balls full hg prog D₀.stage (.here _) h⟩

include R hq hg balls full in
theorem scalar_lifts : HasScalarLifts Z₁ q :=
  (R.trials C hq hg balls full x u Regular.splitPairs).scalar_lifts balls full hg
end Ribbon
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
namespace Ribbon
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {M : Forgotten b hb}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Faithful.letter b hb
local notation "𝒢" => (Form.atom (Faithful.letter b hb) : Form b hb (Faithful.letter b hb))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open LeanK6.TraceBounds.Stage LeanK6.Ultra

theorem along {F A B T : Type} [Field F] [Fintype A] [Fintype B] [Fintype T] [DecidableEq T]
    (L : T → Matrix B B F) (Q₀ : Matrix B A F) (f : Matrix A (T × A) F)
    (e : Q₀ * f = State.op L * ((1 : Matrix T T F) ⊗ₖ Q₀)) (t : T) :
    Q₀ * Matrix.of (fun i j => f i (t,j)) = L t * Q₀ := by
  ext i j
  have h := congrArg (fun z => z i (t,j)) e
  simpa [Matrix.mul_apply,Fintype.sum_prod_type,State.op,Matrix.kronecker_apply,
    Matrix.one_apply,ite_mul,mul_ite] using h

include R in
theorem closure : Closure M := by
  intro X P x u B _ _ _ C q g L f r hq hg he hL hf
  let Z := fun t : X.V => Matrix.of fun i j => f i (t,j)
  obtain ⟨hf,hbound⟩ := hf
  have hcomp := R.compatible x u Z L hf hL
  have B₀ : ScalarBalls (ν p) := fun x r h => local_spherical p x r h
  exact ⟨hL,hbound.trans (closure_bound (M.aux hs x u) Z L q (along L q f he)
    hcomp (R.scalar_lifts C hq hg B₀ (ν_surjective p) x u))⟩
end Ribbon
end LeanK6.Power.Half.Double.Forgotten

end
