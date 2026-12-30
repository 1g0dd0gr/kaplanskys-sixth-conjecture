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

public import LeanK6.Divisibility.TensorPowers.WordStabilization
public import LeanK6.Divisibility.TensorPowers.TensorDefect

@[expose] public section

/-!
# Stabilized operation and trace estimates (§6.1)

Fixed costs disappear on passing to the limit for composition, tensor products,
incoming maps, the unit and the trace. A degree-one dual comparison bounds the
stabilized trace gap.
-/

noncomputable section
namespace LeanK6.Power
open LeanK6.Orthogonal Module

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
variable {P : Words K V} {Q : Words K W} {R : Words K Z}
    {w : AddValuation K (WithTop ℝ)} {A A' B B' C C' D E : ℝ}

/-- The degree-one cost defines an additive norm on the original space, which may differ
from W 1. -/
theorem Coarse.first_norm (H : Coarse P w A A') : IsNorm w (fun x => P.pure x 1) := by
  let F : V →ₗ[K] P.W 1 := (P.word 1).toLinearMap (fun _ => 0) 0
  have hF (x : V) : F x = P.word 1 (fun _ => x) := by
    change P.word 1 (Function.update (fun _ => (0:V)) 0 x) = _
    apply congrArg (P.word 1)
    ext i
    rw [Subsingleton.elim i 0,Function.update_self]
  have hinj : Function.Injective F := by
    intro x y he
    by_contra hn
    apply H.first (x-y) (sub_ne_zero.mpr hn)
    unfold Words.pure Words.cost
    rw [← hF,map_sub,he,sub_self,(H.norm 1).zero]
  have he : (fun x => P.pure x 1) = P.b 1 ∘ F := by
    ext x
    rw [Function.comp_apply,hF]
    rfl
  rw [he]
  exact (H.norm 1).pullback _ hinj

/-- The gain measured on all powers survives without the additive cost. -/
theorem Coarse.incoming (H : Coarse P w A A') (x : V) (t : WithTop ℝ)
    (h : ∀ n : ℕ, n • t ≤ (D : WithTop ℝ) + P.pure x n) :
    t ≤ P.stable A x := by
  by_cases hx : x = 0
  · rw [hx,P.stable_zero]; exact le_top
  rw [P.stable_ne_zero hx]
  have ht : t ≠ ⊤ := by
    have h₁ := h 1
    rw [one_smul] at h₁
    exact ne_top_of_le_ne_top
      (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top,H.pure_ne hx 1⟩) h₁
  obtain ⟨s,rfl⟩ := WithTop.ne_top_iff_exists.mp ht
  apply WithTop.coe_le_coe.mpr
  apply (H.tracks hx).lower (C := D)
  intro n
  have hn := h n
  rwa [← WithTop.coe_nsmul,nsmul_eq_mul,H.pure_eq hx,← WithTop.coe_add,
    WithTop.coe_le_coe,add_comm D] at hn

theorem Coarse.unit_value (H : Coarse P w A A') (x : V)
    (hl : ∀ n : ℕ, (0 : WithTop ℝ) ≤ (D : WithTop ℝ) + P.pure x n)
    (hu : ∀ n : ℕ, P.pure x n ≤ (E : WithTop ℝ)) : P.stable A x = 0 := by
  apply le_antisymm _ (H.incoming (D := D) x 0 (by simpa only [smul_zero]))
  have hx : x ≠ 0 := by
    intro hz
    have hi := hu 1
    rw [hz,H.zero_power 1 Nat.zero_lt_one,top_le_iff] at hi
    exact WithTop.coe_ne_top hi
  rw [P.stable_ne_zero hx,← WithTop.coe_zero,WithTop.coe_le_coe]
  apply (H.tracks hx).bound (C := E)
  intro n
  have hn := hu n
  rw [H.pure_eq hx,WithTop.coe_le_coe] at hn
  simpa only [mul_zero,zero_add] using hn

/-- Composition, or one direction of tensor multiplication. The
hypothesis only concerns the given powers of the three maps. -/
theorem Coarse.stable_lower (H : Coarse P w A A') (J : Coarse Q w B B') (L : Coarse R w C C')
    (x : V) (y : W) (z : Z)
    (h : ∀ n, P.pure x n + Q.pure y n ≤ (D : WithTop ℝ) + R.pure z n) :
    P.stable A x + Q.stable B y ≤ R.stable C z := by
  by_cases hz : z = 0
  · rw [hz,R.stable_zero]; exact le_top
  have h₁ : P.pure x 1 + Q.pure y 1 ≠ ⊤ := ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top,L.pure_ne hz 1⟩) (h 1)
  have hx : x ≠ 0 := fun he => (WithTop.add_ne_top.mp h₁).1 (he ▸ H.zero_power 1 Nat.zero_lt_one)
  have hy : y ≠ 0 := fun he => (WithTop.add_ne_top.mp h₁).2 (he ▸ J.zero_power 1 Nat.zero_lt_one)
  rw [P.stable_ne_zero hx,Q.stable_ne_zero hy,R.stable_ne_zero hz,
    ← WithTop.coe_add,WithTop.coe_le_coe]
  apply (H.tracks hx).add_bound (J.tracks hy) (L.tracks hz) (C := D)
  intro n
  have hn := h n
  rwa [H.pure_eq hx,J.pure_eq hy,L.pure_eq hz,← WithTop.coe_add,← WithTop.coe_add,
    WithTop.coe_le_coe,add_comm D] at hn

theorem Coarse.stable_upper (H : Coarse P w A A') (J : Coarse Q w B B') (L : Coarse R w C C')
    (x : V) (y : W) (z : Z)
    (h : ∀ n, R.pure z n ≤ (E : WithTop ℝ) + (P.pure x n + Q.pure y n)) :
    R.stable C z ≤ P.stable A x + Q.stable B y := by
  by_cases hx : x = 0
  · rw [hx,P.stable_zero,WithTop.top_add]; exact le_top
  by_cases hy : y = 0
  · rw [hy,Q.stable_zero,WithTop.add_top]; exact le_top
  have h₁ : R.pure z 1 ≠ ⊤ := ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top,
      WithTop.add_ne_top.mpr ⟨H.pure_ne hx 1,J.pure_ne hy 1⟩⟩) (h 1)
  have hz : z ≠ 0 := fun he => h₁ (he ▸ L.zero_power 1 Nat.zero_lt_one)
  rw [P.stable_ne_zero hx,Q.stable_ne_zero hy,R.stable_ne_zero hz,
    ← WithTop.coe_add,WithTop.coe_le_coe]
  apply (L.tracks hz).le ((H.tracks hx).plus (J.tracks hy)) (C := E)
  intro n
  have hn := h n
  rwa [H.pure_eq hx,J.pure_eq hy,L.pure_eq hz,← WithTop.coe_add,← WithTop.coe_add,
    WithTop.coe_le_coe,add_comm E] at hn

/-- A fixed cost in each direction gives exact multiplicativity. -/
theorem Coarse.stable_product (H : Coarse P w A A') (J : Coarse Q w B B') (L : Coarse R w C C')
    (x : V) (y : W) (z : Z)
    (hl : ∀ n, P.pure x n + Q.pure y n ≤ (D : WithTop ℝ) + R.pure z n)
    (hu : ∀ n, R.pure z n ≤ (E : WithTop ℝ) + (P.pure x n + Q.pure y n)) :
    R.stable C z = P.stable A x + Q.stable B y :=
  le_antisymm (H.stable_upper J L x y z hu) (H.stable_lower J L x y z hl)

theorem Coarse.trace (H : Coarse P w A A') (J : Coarse Q w B B') (x : V) (y : W) (a : K)
    (h : ∀ n, P.pure x n + Q.pure y n ≤ (D : WithTop ℝ) + w (a^n)) :
    P.stable A x + Q.stable B y ≤ w a := by
  by_cases ha : a = 0
  · rw [ha,w.map_zero]; exact le_top
  have h₁ : P.pure x 1 + Q.pure y 1 ≠ ⊤ := ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top,w.ne_top_iff.mpr (pow_ne_zero 1 ha)⟩) (h 1)
  have hx : x ≠ 0 := fun he => (WithTop.add_ne_top.mp h₁).1 (he ▸ H.zero_power 1 Nat.zero_lt_one)
  have hy : y ≠ 0 := fun he => (WithTop.add_ne_top.mp h₁).2 (he ▸ J.zero_power 1 Nat.zero_lt_one)
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr ha)
  rw [P.stable_ne_zero hx,Q.stable_ne_zero hy,← ht,← WithTop.coe_add,WithTop.coe_le_coe]
  apply (H.tracks hx).trace (J.tracks hy) (C := D)
  intro n
  have hn := h n
  rwa [H.pure_eq hx,J.pure_eq hy,w.map_pow,← ht,← WithTop.coe_nsmul,nsmul_eq_mul,
    ← WithTop.coe_add,← WithTop.coe_add,WithTop.coe_le_coe,add_comm D] at hn

/-- The direction of the dual comparison is reversed. -/
theorem dual_compare [FiniteDimensional K V] (hs : V → WithTop ℝ) (ht : V → WithTop ℝ)
    (a : IsNorm w hs) (b : IsNorm w ht)
    (ball : ScalarBalls w) (full : Function.Surjective w) (c : ℝ)
    (h : ∀ x, hs x ≤ (c : WithTop ℝ) + ht x) (f : Dual K V) :
    dual w ht f ≤ (c : WithTop ℝ) + dual w hs f := by
  have h' (x : V) : ((-c : ℝ) : WithTop ℝ) + hs x ≤ ht x := by
    have hl := add_le_add_right (h x) ((-c : ℝ) : WithTop ℝ)
    rwa [← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at hl
  have d : ((-c : ℝ) : WithTop ℝ) + dual w ht f ≤ dual w hs f := by
    apply (a.dual_iff ball full f _).mpr
    intro x
    rw [add_comm _ (dual w ht f),add_assoc]
    exact (add_le_add_right (h' x) _).trans (b.dual_le ball full _ _)
  have hd := add_le_add_right d (c : WithTop ℝ)
  rwa [← add_assoc,← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero,zero_add] at hd

/-- The stable trace gap follows from the upper trace test on powers and the coarse dual
upper comparison in degree one. -/
theorem Coarse.stable_pairing [FiniteDimensional K V] (H : Coarse P w A A')
    (J : Coarse Q w B B') (ball : ScalarBalls w) (full : Function.Surjective w)
    (e : W ≃ₗ[K] Dual K V)
    (ht : ∀ x y n, Q.pure y n + P.pure x n ≤ (D : WithTop ℝ) + w ((e y x)^n))
    (hr : ∀ y, dual w (fun x => P.pure x 1) (e y) ≤ (E : WithTop ℝ) + Q.pure y 1) :
    PairingGap w (P.stable A) (Q.stable B) e ((A+E+B : ℝ) : WithTop ℝ) where
  lower y := by
    apply (H.stable_norm.dual_iff ball full _ _).mpr
    intro x
    exact J.trace H y x (e y x) (ht x y)
  upper y := by
    have hdual := dual_compare _ _ H.first_norm H.stable_norm ball full A
      (fun x => (H.pure_one x).1) (e y)
    apply hdual.trans
    simp only [WithTop.coe_add,add_assoc]
    exact add_le_add_right ((hr y).trans (add_le_add_right (J.pure_one y).1 _)) _

/-- The value of a power represented as one block is preserved under an identification of
word models with uniformly bounded distortion. -/
theorem Coarse.block_value (H : Coarse P w A A') (J : Coarse Q w B B')
    {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) (m : ℕ)
    (h : ∀ n, |Q.seq y n - P.seq x (m*n)| ≤ D) :
    Q.stable B y = m • P.stable A x := by
  rw [Q.stable_ne_zero hy,P.stable_ne_zero hx,← WithTop.coe_nsmul,nsmul_eq_mul,
    WithTop.coe_eq_coe]
  exact (J.tracks hy).near ((H.tracks hx).repeat_block m) h

end LeanK6.Power
