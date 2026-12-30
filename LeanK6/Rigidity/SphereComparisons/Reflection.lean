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

public import LeanK6.Rigidity.SphereComparisons.Cap
public import LeanK6.ColoredSpheres.RibbonOperators.Color
public import LeanK6.ColoredSpheres.RibbonOperators.Nested
public import LeanK6.ColoredSpheres.RibbonOperators.Tracks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500

/-! # The positive half-twist and the contragredient right factor -/

namespace LeanK6.ColoredSpheres.Braid.DiskBraids
noncomputable section

theorem under_end_succ (m l t : ℕ) :
    under m l (t+1) = under m l t * gen m (l+t) := by
  induction t generalizing l with
  | zero => simp [under]
  | succ t ih =>
    change gen m l * under m (l+1) (t+1) =
      (gen m l * under m (l+1) t) * gen m (l+(t+1))
    have hidx : (l+1)+t = l+(t+1) := by omega
    rw [ih (l+1), hidx, mul_assoc]

theorem over_end_succ (m l t : ℕ) :
    over m l (t+1) = gen m (l+t) * over m l t := by
  induction t generalizing l with
  | zero => simp [over]
  | succ t ih =>
    change over m (l+1) (t+1) * gen m l =
      gen m (l+(t+1)) * (over m (l+1) t * gen m l)
    have hidx : (l+1)+t = l+(t+1) := by omega
    rw [ih (l+1), hidx, mul_assoc]

def positiveTriangle (m : ℕ) : ℕ → Disk m
  | 0 => 1
  | t+1 => under m 0 (t+1) * positiveTriangle m t

theorem triangle_commute_right (m t j : ℕ) (hj : t < j) :
    Commute (gen m j) (positiveTriangle m t) := by
  induction t with
  | zero => exact Commute.one_right _
  | succ t ih =>
    change Commute (gen m j) (under m 0 (t+1) * positiveTriangle m t)
    have hu : Commute (gen m j) (under m 0 (t+1)) := by
      apply commute_under
      intro i _ hi
      exact ((relations m).far i j (by omega)).symm
    exact hu.mul_right (ih (by omega))

theorem positiveTriangle_two_orders (m t : ℕ) :
    positiveTriangle m (t+1) =
      positiveTriangle m t * over m 0 (t+1) := by
  induction t with
  | zero => simp [positiveTriangle, under, over]
  | succ t ih =>
    change under m 0 (t+1+1) * positiveTriangle m (t+1) =
      positiveTriangle m (t+1) * over m 0 (t+1+1)
    have hu := under_end_succ m 0 (t+1)
    have ho := over_end_succ m 0 (t+1)
    rw [Nat.zero_add] at hu ho
    have hc := triangle_commute_right m t (t+1) (by omega)
    calc
      _ = (under m 0 (t+1) * gen m (t+1)) *
          (positiveTriangle m t * over m 0 (t+1)) :=
        congrArg₂ (· * ·) hu ih
      _ = under m 0 (t+1) * ((gen m (t+1) * positiveTriangle m t) *
          over m 0 (t+1)) := by simp only [mul_assoc]
      _ = (under m 0 (t+1) * positiveTriangle m t) *
          (gen m (t+1) * over m 0 (t+1)) := by
        rw [hc.eq]
        simp only [mul_assoc]
      _ = _ := congrArg (fun a => positiveTriangle m (t+1) * a) ho.symm

end
end LeanK6.ColoredSpheres.Braid.DiskBraids

namespace LeanK6.ColoredSpheres.Braid.DiskBraids
noncomputable section

theorem shuffle_over_move_to_end {α : Type*} (m : ℕ)
    (pre xs tail : List α) (a : α)
    (hlen : (pre ++ (a :: (xs ++ tail))).length = m) :
    shuffle m (over m pre.length xs.length) (pre ++ (a :: (xs ++ tail))) =
      (pre ++ xs) ++ (a :: tail) := by
  induction xs generalizing pre with
  | nil => simp [over]
  | cons b xs ih =>
    let pre' := pre ++ [b]
    have hpre : pre'.length = pre.length+1 := by simp [pre']
    have hswap :
        shuffle m (gen m pre.length) (pre ++ (a :: ((b :: xs) ++ tail))) =
          pre' ++ (a :: (xs ++ tail)) := by
      rw [shuffle_gen, switch_apply, ite_eq_left hlen]
      simpa only [pre', List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
        (exchange_pos pre a b (xs ++ tail))
    have hlen' : (pre' ++ (a :: (xs ++ tail))).length = m := by
      rw [← hswap, shuffle_length, hlen]
    change shuffle m (over m (pre.length+1) xs.length * gen m pre.length)
        (pre ++ (a :: ((b :: xs) ++ tail))) =
      (pre ++ (b :: xs)) ++ (a :: tail)
    rw [map_mul, Equiv.Perm.mul_apply, hswap, ← hpre, ih pre' hlen']
    simp only [pre', List.append_assoc, List.singleton_append, List.nil_append]

theorem positiveTriangle_shuffle_reverse_prefix {α : Type*} (m : ℕ)
    (xs tail : List α) (a : α) (hlen : (a :: (xs ++ tail)).length = m) :
    shuffle m (positiveTriangle m xs.length) (a :: (xs ++ tail)) =
      (a :: xs).reverse ++ tail := by
  induction xs generalizing a tail with
  | nil => simp [positiveTriangle]
  | cons b xs ih =>
    have hm :
        shuffle m (over m 0 (xs.length+1)) (a :: ((b :: xs) ++ tail)) =
          (b :: xs) ++ (a :: tail) := by
      exact shuffle_over_move_to_end m [] (b :: xs) tail a hlen
    have hlen' : (b :: (xs ++ (a :: tail))).length = m := by
      change ((b :: xs) ++ (a :: tail)).length = m
      rw [← hm, shuffle_length, hlen]
    change shuffle m (positiveTriangle m (xs.length+1))
        (a :: ((b :: xs) ++ tail)) =
      (a :: b :: xs).reverse ++ tail
    rw [positiveTriangle_two_orders, map_mul, Equiv.Perm.mul_apply, hm]
    change shuffle m (positiveTriangle m xs.length)
        (b :: (xs ++ (a :: tail))) = (a :: b :: xs).reverse ++ tail
    rw [ih (a := b) (tail := a :: tail) hlen']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
    rfl

theorem positiveTriangle_shuffle_reverse {α : Type*} (m : ℕ)
    (p : List α) (hlen : p.length = m) :
    shuffle m (positiveTriangle m (p.length - 1)) p = p.reverse := by
  cases p with
  | nil => simp [positiveTriangle]
  | cons a xs =>
    have h := positiveTriangle_shuffle_reverse_prefix m xs [] a (by simpa using hlen)
    simpa using h

end
end LeanK6.ColoredSpheres.Braid.DiskBraids

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J] {I : Type w}

theorem positiveBack_exists
    {m : ℕ} (C : I → Label k J) (T : Crossing k J) (r : List I) (hm : r.length = m) :
    ∃ f : (wordOf C r.reverse).X ≃ₗ[k] (wordOf C r).X,
      Tracks C T (positiveTriangle m (m - 1)) f := by
  have hr : r.reverse.length = m := by simpa using hm
  have he : shuffle m (positiveTriangle m (m - 1)) r.reverse = r := by
    simpa only [List.length_reverse, hm, List.reverse_reverse] using
      (positiveTriangle_shuffle_reverse m r.reverse hr)
  obtain ⟨f,hf,_,_⟩ := track_exists C T (positiveTriangle m (m - 1)) hr he
  exact ⟨f,hf⟩

def positiveBack
    {m : ℕ} (C : I → Label k J) (T : Crossing k J) (r : List I) (hm : r.length = m) :
    (wordOf C r.reverse).X ≃ₗ[k] (wordOf C r).X :=
  (positiveBack_exists C T r hm).choose

theorem positiveBack_tracks
    {m : ℕ} (C : I → Label k J) (T : Crossing k J) (r : List I) (hm : r.length = m) :
    Tracks C T (positiveTriangle m (m - 1)) (positiveBack C T r hm) :=
  (positiveBack_exists C T r hm).choose_spec
end LeanK6.ColoredSpheres.Braid.RibbonOperators
end

namespace LeanK6.ColoredSpheres.Braid.DiskBraids
noncomputable section

theorem positiveTriangle_generator_reverse (m t i : ℕ) (ht : t < m) (hi : i < t) :
    positiveTriangle m t * gen m i =
      gen m (t-1-i) * positiveTriangle m t := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    by_cases hit : i < t
    · let j := t-1-i
      have hj : j + 1 < 0 + (t+1) := by dsimp [j]; omega
      have hidx : j+1 = t+1-1-i := by dsimp [j]; omega
      have hshift : under m 0 (t+1) * gen m j =
          gen m (j+1) * under m 0 (t+1) :=
        (under_shift (m := m) (l := 0) (t := t+1) (i := j)
          (by omega) (Nat.zero_le _) hj).symm
      have hind : positiveTriangle m t * gen m i =
          gen m j * positiveTriangle m t :=
        ih i (by omega) hit
      change (under m 0 (t+1) * positiveTriangle m t) * gen m i =
        gen m (t+1-1-i) * (under m 0 (t+1) * positiveTriangle m t)
      calc
        _ = under m 0 (t+1) * (gen m j * positiveTriangle m t) := by
          rw [mul_assoc, hind]
        _ = gen m (j+1) * (under m 0 (t+1) * positiveTriangle m t) := by
          rw [← mul_assoc, hshift, mul_assoc]
        _ = _ := by rw [hidx]
    · have hi' : i = t := by omega
      subst i
      have hidx : t+1-1-t = 0 := by omega
      rw [hidx]
      by_cases ht0 : t = 0
      · subst t
        simp [positiveTriangle, under]
      · let j := t-1
        have hjt : j+1 = t := by dsimp [j]; omega
        have hj : j+1 < 0+(t+1) := by omega
        have hj0 : t-1-j = 0 := by dsimp [j]; omega
        have hshift := over_shift (m := m) (l := 0) (t := t+1) (i := j)
          (by omega) (Nat.zero_le _) hj
        rw [hjt] at hshift
        have hind := ih j (by omega) (show j < t by dsimp [j]; omega)
        rw [hj0] at hind
        rw [positiveTriangle_two_orders m t]
        calc
          _ = positiveTriangle m t * (gen m j * over m 0 (t+1)) := by
            rw [mul_assoc, hshift]
          _ = gen m 0 * (positiveTriangle m t * over m 0 (t+1)) := by
            rw [← mul_assoc, hind, mul_assoc]
end
end LeanK6.ColoredSpheres.Braid.DiskBraids
