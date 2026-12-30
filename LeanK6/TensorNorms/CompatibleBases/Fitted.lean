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

public import LeanK6.TensorNorms.TensorTrees.Trace
public import LeanK6.TensorNorms.TensorTrees.Tensor
public import LeanK6.TensorNorms.CompatibleBases.Arrow
public import LeanK6.TensorNorms.CompatibleBases.Gap
public import LeanK6.TensorNorms.TensorWords.System

/-! # Bases of all Hom spaces obtained by passing to the limit -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Tree LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open LeanK6.Orthogonal LeanK6.IntegralTensors LeanK6.AllWords Filter
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option maxHeartbeats 225000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    {hb : Fits b t} {hc : Fits c t}
    {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    {hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J))}
    {L' : S → Letter.{0} t (read c)} {D : Shape S} {F : Rules S}
    {N : ℕ} (T : Data b hb hs S) (R : Bridge hb hc hs hs' T.L L' D F) (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p
local notation "K" => Local p
local notation "Y" => W.obj hs' L' hc

structure Fitted where
  basis : ∀ u v, Basis (T.Idx u v) K (Maps (Y u) (Y v))
  change : ∀ u v, Lattice (fun n => (R.stage n).basis u v) (R.limit.basis u v)
    (T.baseSeq G u v) (basis u v)

namespace Fitted

variable {T R G} (A : T.Fitted R G) (E : T.Good N G) (hN : N ≠ 0)

abbrev val (u v : W S) := coordNorm (ν p) (A.basis u v)

theorem basic (u v : W S) (i : T.Idx u v) :
    R.Rel u v (fun n => (T.basis (G n) u v i).val) (A.basis u v i).val :=
  Bridge.of_coordinates ((A.change u v).vectors i)

theorem limit (u v : W S) {f : ℕ → T.hom u v} {g : Maps (Y u) (Y v)}
    (h : R.Rel u v (fun n => (f n).val) g.val) :
    VectorLimit (T.baseSeq G u v) (A.basis u v) f g :=
  (A.change u v).transfer (Bridge.to_coordinates h.parts)

include E hN in
theorem pairing (u v : W S)
    (e : Maps (Y v) (Y u) ≃ₗ[K] Dual K (Maps (Y u) (Y v)))
    (he : ∀ f g, e f g = Matrix.trace (f.val * g.val)) :
    PairingGap (ν p) (A.val u v) (A.val v u) e (ν p ((N : K)^2)) := by
  apply Tower.gap (T.baseSeq G u v) (T.baseSeq G v u) (T.traceIso u v) N hN
    (E.pairs u v) (E.inverses u v) (A.basis u v) (A.basis v u)
  intro i j
  rw [he]
  exact R.trace_product u v ((A.change u v).vectors i) ((A.change v u).vectors j)

end Fitted

end LeanK6.Simple.Data
