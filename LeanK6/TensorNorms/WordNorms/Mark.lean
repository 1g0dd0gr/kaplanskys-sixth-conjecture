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

public import LeanK6.TensorNorms.WordNorms.TurnMore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Structural morphisms as a family indexed by expressions -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center
open scoped Kronecker

open LeanK6.Flag.TensorSlots
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι K H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {U V W Z : Letter.{0} t (read b)}

inductive Sign (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) :
    {U V : Letter.{0} t (read b)} → Form b hb U → Form b hb V → Matrix V.V U.V K → Prop
  | ident {U : Letter.{0} t (read b)} (u : Form b hb U) : Sign hb hs u u 1
  | inc {m : ℕ} {U : Fin m → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) (i : Fin m) :
    Sign hb hs (u i) (.sum u) (insertCell U i)
  | proj {m : ℕ} {U : Fin m → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) (i : Fin m) :
    Sign hb hs (.sum u) (u i) (removeCell U i)
  | assoc {U V W : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) :
    Sign hb hs ((u.tensor v).tensor w) (u.tensor (v.tensor w))
      (perm K (Equiv.prodAssoc U.V V.V W.V))
  | assoc' {U V W : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) :
    Sign hb hs (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
      (perm K (Equiv.prodAssoc U.V V.V W.V).symm)
  | lunit {U : Letter.{0} t (read b)} (u : Form b hb U) : Sign hb hs (.tensor .unit u) u (perm K (Equiv.punitProd U.V))
  | lunit' {U : Letter.{0} t (read b)} (u : Form b hb U) : Sign hb hs u (.tensor .unit u) (perm K (Equiv.punitProd U.V).symm)
  | runit {U : Letter.{0} t (read b)} (u : Form b hb U) : Sign hb hs (u.tensor .unit) u (perm K (Equiv.prodPUnit U.V))
  | runit' {U : Letter.{0} t (read b)} (u : Form b hb U) : Sign hb hs u (u.tensor .unit) (perm K (Equiv.prodPUnit U.V).symm)
  | dunit : Sign hb hs (.dual hs .unit) .unit (1 : Matrix Unit Unit K)
  | dunit' : Sign hb hs .unit (.dual hs .unit) (1 : Matrix Unit Unit K)
  | reverse {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V) :
    Sign hb hs ((u.tensor v).dual hs) ((v.dual hs).tensor (u.dual hs))
      (perm K (Equiv.prodComm U.V V.V))
  | reverse' {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V) :
    Sign hb hs ((v.dual hs).tensor (u.dual hs)) ((u.tensor v).dual hs)
      (perm K (Equiv.prodComm U.V V.V).symm)
  | pivot {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Sign hb hs u ((u.dual hs).dual hs) (1 : Matrix U.V U.V K)
  | pivot' {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Sign hb hs ((u.dual hs).dual hs) u (1 : Matrix U.V U.V K)
  | braid {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V) :
    Sign hb hs (u.tensor v) (v.tensor u) (cross U.A V.R)
  | unbraid {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V) :
    Sign hb hs (v.tensor u) (u.tensor v) (inverseCross U.A V.R (antipode (read b)))
  | cup {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Sign hb hs .unit ((u.dual hs).tensor u) (Duality.cup K U.V)
  | cupLeft {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Sign hb hs .unit (u.tensor (u.dual hs)) (Duality.cup K U.V)
  | capLeft {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Sign hb hs ((u.dual hs).tensor u) .unit (Duality.cap K U.V)
  | cap {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Sign hb hs (u.tensor (u.dual hs)) .unit (Duality.cap K U.V)

structure Mark (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) where
  U : Letter.{0} t (read b)
  V : Letter.{0} t (read b)
  u : Form b hb U
  v : Form b hb V
  x : Matrix V.V U.V K
  sign : Sign hb hs u v x

namespace Sign
def mark {u : Form b hb U} {v : Form b hb V} {x : Matrix V.V U.V K}
    (h : Sign hb hs u v x) : Mark hb hs := ⟨U,V,u,v,x,h⟩
end Sign

namespace Mark

abbrev Mat (m : Mark hb hs) := Matrix m.V.V m.U.V K
def Listed (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) : Prop :=
  ∀ m : Mark hb hs, m.x ∈ Maps m.U m.V

abbrev Tuple (s : Finset (Mark hb hs)) := ∀ m : ↥s, m.val.Mat
def initial (s : Finset (Mark hb hs)) : Tuple s := fun m => m.val.x
abbrev Entry (s : Finset (Mark hb hs)) := Σ m : ↥s, m.val.V.V × m.val.U.V
def chart (s : Finset (Mark hb hs)) : Tuple s ≃ (Entry s → K) :=
  ⟨fun y m => y m.1 m.2.1 m.2.2,fun a m => Matrix.of fun i j => a ⟨m,i,j⟩,
    fun _ => rfl,fun _ => rfl⟩
end Mark

end LeanK6.Power.Half.Double
