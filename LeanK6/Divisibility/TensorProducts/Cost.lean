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

public import LeanK6.Divisibility.TensorProducts.Fee

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Complete exterior central valuations on sums of paired words. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5900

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
def rate (a : S.I × T.I) : S.UnitBlock T a → WithTop ℝ :=
  Tile.fee Q (S.tile a.1) (T.tile a.2)

def cost : Maps U V → WithTop ℝ :=
  piInf (S.rate Q T) ∘ S.chart T

theorem rate_norm (a : S.I × T.I) : IsNorm (ν p) (S.rate Q T a) :=
  Tile.fee_norm Q (S.tile a.1) (T.tile a.2)

theorem cost_norm : IsNorm (ν p) (S.cost Q T) :=
  IsNorm.piInf_congr (S.rate_norm Q T) (S.chart T)

theorem cost_iff (f : Maps U V) (r : WithTop ℝ) :
    r ≤ S.cost Q T f ↔ ∀ i j, r ≤ Tile.fee Q (S.tile i) (T.tile j) (S.entry T f i j) := by
  rw [cost,Function.comp_apply,piInf,le_fieldInf_iff]
  exact ⟨fun h i j => h (i,j),fun h a => h a.1 a.2⟩

theorem cost_le (f : Maps U V) (i : S.I) (j : T.I) :
    S.cost Q T f ≤ Tile.fee Q (S.tile i) (T.tile j) (S.entry T f i j) :=
  (S.cost_iff Q T f _).mp le_rfl i j

def reverseChart : Maps V U ≃ₗ[Local p] ∀ a : S.I × T.I, T.UnitBlock S (a.2,a.1) where
  toFun f a := T.chart S f (a.2,a.1)
  invFun x := (T.chart S).symm (fun a => x (a.2,a.1))
  left_inv f := (T.chart S).symm_apply_apply f
  right_inv x := by
    funext a
    exact congrFun ((T.chart S).apply_symm_apply (fun i => x (i.2,i.1))) (a.2,a.1)
  map_add' f g := by funext a; rw [map_add]; rfl
  map_smul' c g := by funext a; rw [map_smul]; rfl

theorem reverse_cost :
    T.cost Q S =
      piInf (fun a : S.I × T.I => T.rate Q S (a.2,a.1)) ∘ S.reverseChart T := by
  funext f
  apply le_antisymm
  · apply le_fieldInf_iff.mpr
    intro a
    exact T.cost_le Q S f a.2 a.1
  · apply (T.cost_iff Q S f _).mpr
    intro j i
    exact fieldInf_le (fun a : S.I × T.I => T.rate Q S (a.2,a.1) (S.reverseChart T f a)) (i,j)

variable {r : ℕ} {m : Fin r → ℕ} {w : Slot (BlockIx m) → Local p}
  {GE : Generators (times t t) y (matrixTable m)}
  (Γ : Block.Realizes.{0} GE w)

include γ Γ in
theorem cost_gap (e : Maps V U ≃ₗ[Local p] Dual (Local p) (Maps U V))
    (hex : ∀ f g, e f g = Matrix.trace (f.val * g.val)) :
    PairingGap (ν p) (S.cost Q T) (T.cost Q S) e (ν p (((N*N:ℕ) : Local p)^2)) := by
  have exist (a : S.I × T.I) : ∃ e' : T.UnitBlock S (a.2,a.1) ≃ₗ[Local p]
    Dual (Local p) (S.UnitBlock T a), ∀ f g, e' f g = Matrix.trace (f.val * g.val) :=
    perfect Γ (S.Port a.1) (T.Port a.2)
  choose e' h' using exist
  rw [S.reverse_cost Q T]
  refine PairingGap.piInf_congr (t:=fun a : S.I × T.I => T.rate Q S (a.2,a.1))
    (S.rate_norm Q T) (S.chart T) (S.reverseChart T)
    (fun x r h => local_spherical p x r h) (ν_surjective p)
    e e' ?_ (fun i => Tile.fee_gap Q γ (S.tile i.1) (T.tile i.2) (e' i) (h' i))
  intro f g
  rw [hex,S.trace_blocks T g f]
  exact Finset.sum_congr rfl fun i _ => (h' i _ _).symm

end Cover
end LeanK6.TraceBounds.External
