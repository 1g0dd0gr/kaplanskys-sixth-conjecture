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

public import LeanK6.TensorNorms.TensorTrees.Slide
public import LeanK6.TensorNorms.TensorTrees.Units
public import LeanK6.TensorNorms.TensorTrees.Associators
public import LeanK6.TensorNorms.TensorTrees.Tensor

/-! # Convergence under contracting two consecutive legs -/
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


theorem contract {u v w : W S}
    {f : ℕ → Matrix ((X u).V × (X v).V) Unit k} {f' : Matrix ((Y u).V × (Y v).V) Unit K}
    {g : ℕ → Matrix Unit ((X v).V × (X w).V) k} {g' : Matrix Unit ((Y v).V × (Y w).V) K}
    (hf : R.Rel .unit (u.tensor v) f f') (hg : R.Rel (v.tensor w) .unit g g') :
    R.Rel w u (fun n => slide (f n) (g n)) (slide f' g') := by
  have h₁ := (hf.tensor (R.ident w)).comp (R.lunitInv w)
  have h₂ := (R.assoc u v w).comp h₁
  have h₃ := ((R.ident u).tensor hg).comp h₂
  exact (R.runit u).comp h₃

end Bridge
end LeanK6.Tree
