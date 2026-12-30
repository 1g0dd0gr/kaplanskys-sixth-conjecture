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

public import LeanK6.Divisibility.TensorProducts.Cost
public import LeanK6.Divisibility.TensorProducts.Admit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Testing a central cost threshold block by block. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {y : Slot (ι × ι) → Local p} {he : y = grid (read b) (cop (read b))}
  {N : ℕ} (Q : Central b hb N)
  {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)

variable {U V W : Letter.{0} (times t t) y}
  (S : Cover hb hs he U) (T : Cover hb hs he V) (Z : Cover hb hs he W)

namespace Cover
def Allows (r : WithTop ℝ) (F : Matrix V.V U.V (Local p)) : Prop :=
  ∀ i j, Admits Q (S.tile i) (T.tile j) r (T.proj j * F * S.inc i)

theorem admitted (f : Maps U V) :
    S.Allows Q T (S.cost Q T f) f.val := by
  intro i j
  exact Admits.of_fee (S.entry T f i j) (S.cost_le Q T f i j)

theorem allows_iff (r : WithTop ℝ) (F : Matrix V.V U.V (Local p)) :
    S.Allows Q T r F ↔ ∃ h : F ∈ Maps U V, r ≤ S.cost Q T ⟨F,h⟩ := by
  constructor
  · intro h
    have Ex (i : S.I) (j : T.I) := (h i j).gives_fee (hs:=hs) (he:=he)
    choose f hf hk using Ex
    let g := S.fromBlocks T (fun a => f a.1 a.2)
    have eq : g.val = F := by
      change (∑ i, ∑ j, T.inc j * (f i j).val * S.proj i) = _
      simp only [hf,← Matrix.mul_assoc,← Matrix.sum_mul,T.total,Matrix.one_mul]
      simp only [Matrix.mul_assoc,← Matrix.mul_sum,S.total,Matrix.mul_one]
    have hF : F ∈ Maps U V := eq ▸ g.property
    refine ⟨hF,(S.cost_iff Q T ⟨F,hF⟩ r).mpr ?_⟩
    intro i j
    have heq : S.entry T ⟨F,hF⟩ i j = f i j := Subtype.ext (hf i j).symm
    rw [heq]
    exact hk i j
  · rintro ⟨hF,e⟩ i j
    exact (S.admitted Q T ⟨F,hF⟩ i j).lower e

theorem cost_comp (f : Maps U V) (g : Maps V W) :
    T.cost Q Z g + S.cost Q T f ≤ S.cost Q Z ⟨g.val * f.val,Maps.comp g.property f.property⟩ := by
  let A := S.admitted Q T f
  let B := T.admitted Q Z g
  obtain ⟨_,h⟩ := (S.allows_iff Q Z _ (g.val * f.val)).mp
    (show S.Allows Q Z (T.cost Q Z g + S.cost Q T f) (g.val * f.val) from by
      intro i k
      change Admits _ _ _ _
        (S.entry Z ⟨g.val*f.val,Maps.comp g.property f.property⟩ i k).val
      rw [entry_comp S T Z f g]
      exact Admits.sum _ fun j => (B j k).comp (A i j))
  exact h

end Cover
end LeanK6.TraceBounds.External
