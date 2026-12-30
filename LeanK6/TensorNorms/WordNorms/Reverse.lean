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

public import LeanK6.Divisibility.TensorProducts.Turn
public import LeanK6.TensorNorms.WordNorms.StagedOps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Transposing a staged intertwiner by rigidity -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center
open scoped Kronecker

open LeanK6.Flag.TensorSlots
namespace Loom
theorem bend {K X Y : Type} [Field K] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : Matrix Y X K) :
    perm K (Equiv.prodPUnit X) *
      ((1 ⊗ₖ (Duality.cap K Y * (f ⊗ₖ (1 : Matrix Y Y K)))) *
        (perm K (Equiv.prodAssoc X X Y) *
          ((Duality.cup K X ⊗ₖ (1 : Matrix Y Y K)) * perm K (Equiv.punitProd Y).symm))) =
       fᵀ := by
  ext i j
  rw [perm_mul_entry]
  rw [Matrix.mul_apply]
  simp only [perm_mul_entry,mul_perm_entry]
  simp [Matrix.mul_apply,Matrix.one_apply,Duality.cap,Duality.cup,Fintype.sum_prod_type]

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}

variable (L : Loom hb N hs)
  {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}
theorem reverse {f : ℕ → Matrix V.V U.V (Local p)} (hf : (L.lane u v).Staged f) :
    (L.lane (v.dual hs) (u.dual hs)).Staged (fun k => (f k)ᵀ) := by
  have h := L.after (L.mark (.runit (u.dual hs)))
    (L.after (L.beside (L.mark (.ident (u.dual hs)))
      (L.after (L.mark (.cap v)) (L.beside hf (L.mark (.ident (v.dual hs))))))
      (L.after (L.mark (.assoc (u.dual hs) u (v.dual hs)))
        (L.after (L.beside (L.mark (.cup u)) (L.mark (.ident (v.dual hs))))
          (L.mark (.lunit' (v.dual hs))))))
  simp_rw [← bend (f _)]
  exact h
end Loom
end LeanK6.Power.Half.Double
