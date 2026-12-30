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

public import LeanK6.TensorNorms.WordNorms.Roll
public import LeanK6.TensorNorms.Filtrations.Rebuild
public import LeanK6.TensorNorms.FusionNorms.Wave

@[expose] public section

/-!
# Naturality in the second argument of a half-braiding in K
-/


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central.Wave

section
variable {K ι D V W : Type*} [Field K] [Fintype ι] [Fintype D] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {t : Table ι} {x : Slot ι → K}

/-- Write the matrix of the half-braiding on Y ⊗ D as C(d,y;y',d').
Only the action on the arrow f in the second slot is prescribed. -/
def UnitNatural {Y : Type*} [DecidableEq Y] (C : D → Y → Y → D → K)
    (f : D → K) : Prop :=
  ∀ d y y', ∑ d', C d y y' d' * f d' = if y' = y then f d else 0

theorem UnitNatural.apply {Y : Type*} [Fintype Y] [DecidableEq Y]
    {C : D → Y → Y → D → K} {f : D → K} (h : UnitNatural C f)
    (z : Y → K) (d : D) (y : Y) :
    ∑ y', ∑ d', C d y y' d' * (z y' * f d') = f d * z y := by
  simp_rw [show ∀ i j, C d y i j * (z i * f j) = C d y i j * f j * z i by
    intros; ring, ← Finset.sum_mul, h d y]
  simp [ite_mul]

/-- Invariant vector in the second argument of a half-braiding. -/
def Invariant (x : Slot ι → K) (B : Action t K W) (f : W → K) : Prop :=
  ∀ h k, ∑ l, B.mat h k l * f l = counit x h * f k

/-- Naturality in the second argument, applied to a morphism from the unit. -/
theorem natural (A : Coaction x V) (B : Action t K W) {f : W → K}
    (h : Invariant x B f) :
    UnitNatural (fun d y y' d' => cross A B (d,y) (y',d')) f := by
  intro d y y'
  have hu := congrArg (fun M : Matrix V V K => M y y') A.counital
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at hu
  simp only [cross,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold Invariant at h
  simp_rw [mul_assoc,← Finset.mul_sum,h]
  convert congrArg (fun z : K => z * f d) hu using 1
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [ite_mul,eq_comm]

end

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}

variable {A B C D : Wave b hb Λ}

theorem Valid.invariant (h : B.Valid) :
    Invariant (read b) B.obj.R (fun i => B.vec i ()) := by
  intro k i
  have hp := congrArg (fun T => T i ()) (h k).symm
  simpa [Matrix.mul_apply,Letter.empty,ActWord.empty,mul_comm (B.vec i ())] using hp

theorem roll (U : Letter.{0} t (read b)) (hB : B.Valid)
    (f : U.V → Local p) (j : B.obj.V) (i : U.V) :
    ∑ a : U.V × B.obj.V, cross U.A B.obj.R (j,i) a * (f a.1 * B.vec a.2 ()) =
      B.vec j () * f i := by
  rw [Fintype.sum_prod_type]
  exact (natural U.A B.obj.R hB.invariant).apply f j i

theorem swap (hQ : Q.Ribbon hs) (A B : Wave b hb Λ) (hB : B.Valid) :
    Same Q (A.join B) (B.join A) := by
  let f : Matrix (B.join A).obj.V (A.join B).obj.V (Local p) := cross A.obj.A B.obj.R
  let g : Matrix (A.join B).obj.V (B.join A).obj.V (Local p) :=
    inverseCross A.obj.A B.obj.R (antipode (read b))
  have hg : g*f = 1 := inverse_left A.obj.A B.obj.R (read_reverse b hb hs)
  have he : f * (A.join B).vec = (B.join A).vec := by
    ext ⟨i,j⟩ _
    exact roll A.obj hB (fun k => A.vec k ()) i j
  refine ⟨⟨_,hQ.braid A.label B.label,he⟩,⟨_,hQ.unbraid A.label B.label,?_⟩⟩
  change g * (B.join A).vec = (A.join B).vec
  rw [← he,← Matrix.mul_assoc,hg,Matrix.one_mul]

theorem middle (hQ : Q.Ribbon hs) (A B C D : Wave b hb Λ) (hC : C.Valid) :
    Same Q ((A.join B).join (C.join D)) ((A.join C).join (B.join D)) :=
  (assoc hQ A B _).trans (((Same.refl hQ A).join
    (((assoc hQ B C D).symm.trans ((swap hQ B C hC).join (Same.refl hQ D))).trans
      (assoc hQ C B D))).trans (assoc hQ A C _).symm)

end Central.Wave
end LeanK6.Power.Half.Double.Fus
