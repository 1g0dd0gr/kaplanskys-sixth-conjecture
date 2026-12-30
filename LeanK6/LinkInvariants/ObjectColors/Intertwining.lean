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

public import LeanK6.LinkInvariants.ColorExpansion.Additivity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ObjectColors
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon LeanK6.Statements LeanK6.Statements.Links
open SphericalLinks Colors Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 200000
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {A : Type} {N M : A → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K d} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    {Q : ∀ i, J →ₐ[K] Matrix (Fin (M i)) (Fin (M i)) K}


structure Change {l m : ℕ} (P : J →ₐ[K] Matrix (Fin l) (Fin l) K)
    (Q : J →ₐ[K] Matrix (Fin m) (Fin m) K) where
  toQ : Matrix (Fin m) (Fin l) K
  toP : Matrix (Fin l) (Fin m) K
  left : toP * toQ = 1
  right : toQ * toP = 1
  intertwines : Rep.Hom P Q toQ

namespace Change

variable {l m : ℕ} {U : J →ₐ[K] Matrix (Fin l) (Fin l) K}
    {V : J →ₐ[K] Matrix (Fin m) (Fin m) K} (e : Change U V)

theorem back : Rep.Hom V U e.toP := by
  intro g
  calc
    U g * e.toP = (e.toP * e.toQ) * U g * e.toP := by rw [e.left,Matrix.one_mul]
    _ = e.toP * V g := by
      rw [Matrix.mul_assoc e.toP,← e.intertwines,Matrix.mul_assoc,Matrix.mul_assoc,e.right,
        Matrix.mul_one]

def transport (S : Summands ρ U) : Summands ρ V where
  copies := S.copies
  color := S.color
  inc i := e.toQ * S.inc i
  proj i := S.proj i * e.toP
  hom i := Rep.comp _ _ _ (S.hom i) e.intertwines
  back i := Rep.comp _ _ _ e.back (S.back i)
  diag i := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc e.toP,e.left,Matrix.one_mul,S.diag]
  off i j h := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc e.toP,e.left,Matrix.one_mul,S.off i j h]
  total := by
    simp only [← Matrix.mul_assoc,← Matrix.sum_mul]
    simp only [Matrix.mul_assoc,← Matrix.mul_sum,S.total,Matrix.mul_one,e.right]

end Change

variable [CharZero K] [∀ i, NeZero (d i)] (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A:=J)))

theorem change_values (ρ : J ≃ₐ[K] SplitAlg K d) (f : ∀ i, Change (P i) (Q i)) (X : Class A) :
    evaluate ρ T hs P X = evaluate ρ T hs Q X := by
  induction X using class_induction with
  | @h C inst L F a =>
    let := Fintype.ofFinite C
    let S := fun i => Classical.choice (Colors.summands ρ (P i))
    rw [ColorExpansion.component_sum S T hs F a,
      ColorExpansion.component_sum (fun i => (f i).transport (S i)) T hs F a]
    rfl

end LeanK6.Divisibility.ObjectColors
end

