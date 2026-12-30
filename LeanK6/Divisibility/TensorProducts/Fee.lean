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

public import LeanK6.Divisibility.TensorProducts.FeeBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 5500

theorem tensor_gap {K X Y V U L R : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    [Module.Finite K V] [Module.Finite K X] [Module.Finite K U] [Module.Finite K Y]
    [Module.Finite K L]
    {w : AddValuation K (WithTop ℝ)} {s : X → WithTop ℝ} {t : Y → WithTop ℝ}
    {r : V → WithTop ℝ} {q : U → WithTop ℝ}
    (hx : IsNorm w s) (hy : IsNorm w t) (hv : IsNorm w r) (hu : IsNorm w q)
    (B : ScalarBalls w) (hw : Function.Surjective w)
    (f : X ⊗[K] Y ≃ₗ[K] L) (g : V ⊗[K] U ≃ₗ[K] R) (e : R ≃ₗ[K] Dual K L)
    (e₁ : V ≃ₗ[K] Dual K X) (e₂ : U ≃ₗ[K] Dual K Y)
    (he : ∀ v u x y, e (g (v ⊗ₜ[K] u)) (f (x ⊗ₜ[K] y)) = e₁ v x * e₂ u y)
    {C : WithTop ℝ} (g₁ : PairingGap w s r e₁ C) (g₂ : PairingGap w t q e₂ C) :
    PairingGap w (projective s t ∘ f.symm) (projective r q ∘ g.symm) e (C+C) :=
  have : Module.Finite K (X ⊗[K] Y) :=
    Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective
  transport_gap (hx.projective_norm hy B hw) B hw f g e
    (PairingGap.projective_tensor hx hy hv hu B hw e₁ e₂ _ he g₁ g₂)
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

theorem trace_pure (f : Maps Y.L X.L) (g : Maps Y.R X.R) (a : Maps X.L Y.L) (c : Maps X.R Y.R) :
    Matrix.trace ((separate b hb hs he Y.L Y.R X.L X.R (f ⊗ₜ[Local p] g)).val *
      (separate b hb hs he X.L X.R Y.L Y.R (a ⊗ₜ[Local p] c)).val) =
      Matrix.trace (f.val * a.val) * Matrix.trace (g.val * c.val) := by
  have h := congrArg₂ (fun F : Matrix X.V Y.V (Local p) => fun G : Matrix Y.V X.V (Local p) =>
    Matrix.trace (F*G)) (separate_tmul b hb hs he Y.L Y.R X.L X.R f g)
      (separate_tmul b hb hs he X.L X.R Y.L Y.R a c)
  refine h.trans ?_
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
include γ in
theorem fee_gap (e : Maps (Y.out hs he) (X.out hs he) ≃ₗ[Local p]
    Dual (Local p) (Maps (X.out hs he) (Y.out hs he)))
    (hex : ∀ f g, e f g = Matrix.trace (f.val * g.val)) :
    PairingGap (ν p) (fee Q X Y) (fee Q Y X) e (ν p (((N*N:ℕ) : Local p)^2)) := by
  obtain ⟨e₁,h₁⟩ := perfect γ X.L Y.L
  obtain ⟨e₂,h₂⟩ := perfect γ X.R Y.R
  have B : ScalarBalls (ν p) := fun x r h => local_spherical p x r h
  have hw := ν_surjective p
  have hval : ν p (((N*N:ℕ) : Local p)^2) =
      ν p ((N : Local p)^2) + ν p ((N : Local p)^2) := by
    rw [Nat.cast_mul,mul_pow,AddValuation.map_mul]
  rw [hval]
  unfold fee
  refine tensor_gap (Q.norm X.l Y.l) (Q.norm X.r Y.r) (Q.norm Y.l X.l) (Q.norm Y.r X.r)
    B hw (separate b hb hs he X.L X.R Y.L Y.R) (separate b hb hs he Y.L Y.R X.L X.R)
    e e₁ e₂ ?_ (Q.gap X.l Y.l e₁ h₁) (Q.gap X.r Y.r e₂ h₂)
  intro f g a c
  exact (hex _ _).trans ((trace_pure (hs:=hs) (he:=he) X Y f g a c).trans
    (congrArg₂ (· * ·) (h₁ f a) (h₂ g c)).symm)
end Tile
end LeanK6.TraceBounds.External
