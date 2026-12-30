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

public import LeanK6.TensorNorms.TensorTrees.Bridge
public import LeanK6.TensorNorms.TensorTrees.Steps

/-! # Structural morphisms for any ordered finite sum -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J)))
    (L : S → Letter.{0} t (read b)) (L' : S → Letter.{0} t (read c))
    (D : Shape S) (F : Rules S)
local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc


open LeanK6.Flag.TensorSlots
attribute [local implicit_reducible] State.sumWord

theorem inc {m : ℕ} (u : Fin m → W S) (i : Fin m) :
    R.Rel (u i) (.sum u) (fun _ => insertCell (fun j => X (u j)) i)
      (insertCell (fun j => Y (u j)) i) := by
  refine ⟨fun n => (R.stage n).legal (.inc (fun j => .atom (X (u j))) i),
    R.limit.legal (.inc (fun j => .atom (Y (u j))) i),fun a j l => ?_⟩
  apply Block.delta (j = ⟨i,l⟩)
  · intro n
    rw [Frame.part,Matrix.mul_assoc]
    exact (R.start n (.sum u)).dual a j ⟨i,l⟩
  · rw [Frame.part,Matrix.mul_assoc]
    exact (R.finish (.sum u)).dual a j ⟨i,l⟩

theorem proj {m : ℕ} (u : Fin m → W S) (i : Fin m) :
    R.Rel (.sum u) (u i) (fun _ => removeCell (fun j => X (u j)) i)
      (removeCell (fun j => Y (u j)) i) := by
  refine ⟨fun n => (R.stage n).legal (.proj (fun j => .atom (X (u j))) i),
    R.limit.legal (.proj (fun j => .atom (Y (u j))) i),fun a j l => ?_⟩
  exact Block.delta ((⟨i,j⟩ : (copies D F (.sum u)).I a) = l)
    (fun n => (R.start n (.sum u)).dual a ⟨i,j⟩ l)
    ((R.finish (.sum u)).dual a ⟨i,j⟩ l)

end Bridge
end LeanK6.Tree
