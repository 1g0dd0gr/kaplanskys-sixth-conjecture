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

public import LeanK6.Divisibility.TensorProducts.Cover
public import LeanK6.TensorNorms.WordNorms.Atlas
public import LeanK6.Algebra.Splittings.TracePerfect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Bounds on pairs of blocks and the two-factor trace estimate
-/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5900

theorem transport_gap {K X Y V U : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [Module.Finite K V] [Module.Finite K X]
    {w : AddValuation K (WithTop ℝ)} {s : X → WithTop ℝ} {t : Y → WithTop ℝ}
    (h : IsNorm w s) (B : ScalarBalls w) (hw : Function.Surjective w)
    (f : X ≃ₗ[K] V) (g : Y ≃ₗ[K] U) (e : U ≃ₗ[K] Dual K V)
    {C : WithTop ℝ} (q : PairingGap w s t (g.trans (e.trans f.dualMap)) C) :
    PairingGap w (s ∘ f.symm) (t ∘ g.symm) e C := by
  have h' : IsNorm w (s ∘ f.symm) := h.pullback f.symm.toLinearMap f.symm.injective
  have eq (y : U) : dual w (s ∘ f.symm) (e y) = dual w s (f.dualMap (e y)) := by
    apply le_antisymm
    · apply (h.dual_iff B hw _ _).mpr
      intro x
      simpa only [Function.comp_apply,f.symm_apply_apply] using! h'.dual_le B hw (e y) (f x)
    · apply (h'.dual_iff B hw _ _).mpr
      intro v
      have k := h.dual_le B hw (f.dualMap (e y)) (f.symm v)
      change _ ≤ w (e y (f (f.symm v))) at k
      rwa [f.apply_symm_apply] at k
  constructor
  · intro y
    rw [eq]
    simpa only [LinearEquiv.trans_apply,g.apply_symm_apply] using! q.lower (g.symm y)
  · intro y
    rw [eq]
    simpa only [LinearEquiv.trans_apply,g.apply_symm_apply] using! q.upper (g.symm y)

theorem perfect {K' : Type} [Field K'] [CharZero K']
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {x : Slot ι → K'}
    {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → K'}
    {G : Generators t x (matrixTable d)}
    (γ : Block.Realizes.{0} G z) (U V : Letter.{0} t x) :
    ∃ e : Maps V U ≃ₗ[K'] Dual K' (Maps U V), ∀ f g, e f g = Matrix.trace (f.val * g.val) := by
  rw [← γ.arrows V U,← γ.arrows U V]
  exact ⟨arrows.tracePerfect _ _,fun _ _ => rfl⟩

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {y : Slot (ι × ι) → Local p} {he : y = grid (read b) (cop (read b))}
  {N : ℕ} (Q : Central b hb N)
  {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)

namespace Tile
variable (X Y : Tile b hb)

def fee : Maps (X.out hs he) (Y.out hs he) → WithTop ℝ :=
  projective (Q.r X.l Y.l) (Q.r X.r Y.r) ∘
    (separate b hb hs he X.L X.R Y.L Y.R).symm

theorem fee_norm : IsNorm (ν p) (fee (hs:=hs) (he:=he) Q X Y) :=
  ((Q.norm X.l Y.l).projective_norm (Q.norm X.r Y.r)
    (fun x r h => local_spherical p x r h) (ν_surjective p)).pullback
    (separate b hb hs he X.L X.R Y.L Y.R).symm.toLinearMap
    (separate b hb hs he X.L X.R Y.L Y.R).symm.injective

theorem fee_on_pure (f : Maps X.L Y.L) (g : Maps X.R Y.R) :
    fee Q X Y (separate b hb hs he X.L X.R Y.L Y.R (f ⊗ₜ[Local p] g)) =
    Q.r X.l Y.l f + Q.r X.r Y.r g := by
  rw [fee,Function.comp_apply,LinearEquiv.symm_apply_apply]
  exact (Q.norm X.l Y.l).projective_pure (Q.norm X.r Y.r)
    (fun x r h => local_spherical p x r h) (ν_surjective p) f g


end Tile
end LeanK6.TraceBounds.External
