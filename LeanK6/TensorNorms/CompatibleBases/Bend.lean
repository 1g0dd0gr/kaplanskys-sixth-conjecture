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

public import LeanK6.TensorNorms.CompatibleBases.Scaled
public import LeanK6.TensorNorms.WordNorms.Reverse

/-! # Transposition and the opposite dual identification -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 80000
set_option Elab.async false
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable {T G} {u v : W S} (D : T.Good N G)

namespace Bound
include D

theorem bend_in (u v : W S) :
    T.Bound G v.dual (u.dual.tensor (u.tensor v.dual)) (fun _ =>
      perm k (Equiv.prodAssoc (T.X u).V (T.X u).V (T.X v).V) *
        ((Duality.cup k (T.X u).V ⊗ₖ (1 : Matrix (T.X v).V (T.X v).V k)) *
          perm k (Equiv.punitProd (T.X v).V).symm)) := by
  have h₁ := tensor D (D.cup u).bound (D.ident v.dual).bound
  have h₂ := comp D h₁ (D.lunitInv v.dual).bound
  exact comp D (D.assoc u.dual u v.dual).bound h₂

theorem bend_out {f : ℕ → T.Mat u v} (hf : T.Bound G u v f) :
    T.Bound G (u.dual.tensor (u.tensor v.dual)) (u.dual.tensor .unit) (fun n =>
      ((1 : Matrix (T.X u).V (T.X u).V k) ⊗ₖ
        (Duality.cap k (T.X v).V * (f n ⊗ₖ (1 : Matrix (T.X v).V (T.X v).V k))))) := by
  have h₁ := tensor D hf (D.ident v.dual).bound
  have h₂ := comp D (D.cap v).bound h₁
  exact tensor D (D.ident u.dual).bound h₂

theorem transpose {f : ℕ → T.Mat u v} (hf : T.Bound G u v f) :
    T.Bound G v.dual u.dual (fun n => (f n)ᵀ) := by
  have h := comp D (bend_out D hf) (bend_in D u v)
  exact (comp D (D.runit u.dual).bound h).congr fun n => Loom.bend (f n)

end Bound
end LeanK6.Simple.Data
