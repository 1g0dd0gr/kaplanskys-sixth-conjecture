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

public import LeanK6.InvariantTensors.Contractions.Lex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Satellite permutation antisymmetrizers vanish -/
noncomputable section
set_option maxHeartbeats 650000
namespace LeanK6.IntegralTensors
namespace Permutation
open Equiv
variable {k d : ℕ} {σ τ π : Perm (Fin k)}
namespace Frame
variable {n : ℕ} (F : Frame n) {K : Type*} [Field K]

def patch (c : Fin F.factors) (a : Perm (Fin (F.size c))) : F.Shuffles :=
  Pi.mulSingle c a

theorem patch_mul (c : Fin F.factors) (a b : Perm (Fin (F.size c))) :
    F.patch c (a*b) = F.patch c a * F.patch c b := Pi.mulSingle_mul _ _ _

theorem exchange (y : F.Word) (c : Fin F.factors) {i j : Fin (F.size c)}
    (h : y c i = y c j) :
    F.shuffle (F.patch c (swap i j)) y = y := by
  funext b
  by_cases he : b = c
  · subst b
    funext a
    unfold shuffle patch Retained.act
    rw [Pi.mulSingle_eq_same,show (swap i j).symm = swap i j from rfl,swap_apply_def]
    split_ifs with hi hj
    · exact h.symm.trans (congrArg (y c) hi.symm)
    · exact h.trans (congrArg (y c) hj.symm)
    rfl
  unfold shuffle patch Retained.act
  rw [Pi.mulSingle_eq_of_ne he]
  rfl

theorem transposition (s : Finset (Fin k)) {i j : Fin k} (hi : i ∈ s) (hj : j ∈ s) :
    swap i j ∈ supported s := by
  intro a ha
  exact swap_apply_of_ne_of_ne (fun e => ha (e.symm ▸ hi)) (fun e => ha (e.symm ▸ hj))

def weight (K : Type*) [Field K] (a : Perm (Fin k)) : K := ((Perm.sign a : ℤˣ) : ℤ)

theorem weight_one (K : Type*) [Field K] : weight K (1 : Perm (Fin k)) = 1 := by simp [weight]
theorem weight_neg {i j : Fin k} (h : i ≠ j) (a : Perm (Fin k)) :
    weight K (a * swap i j) = -weight K a := by simp [weight,Perm.sign_swap h]

open Classical in
theorem alternating (π : F.Shuffles) (c : Fin F.factors)
    (s : Finset (Fin (F.size c))) (h : F.rank c < s.card) :
    ∑ a : supported s, weight K a.val • F.shuffler K (π * F.patch c a.val) = 0 := by
  ext x y
  have hc : (Finset.univ : Finset (Fin (F.rank c))).card < s.card := by simpa using h
  obtain ⟨i,hi,j,hj,ne,hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=y c) (fun _ _ => Finset.mem_univ _)
  let b : supported s := ⟨swap i j,transposition s hi hj⟩
  have hb : b ≠ 1 := by
    intro e
    have hx : swap i j i = i := congrArg (fun z : supported s => z.val i) e
    exact ne ((swap_apply_left i j).symm.trans hx).symm
  have hsq : b * b = 1 := Subtype.ext (swap_mul_self i j)
  rw [Matrix.sum_apply,Matrix.zero_apply]
  refine Finset.sum_involution (fun a _ => a*b) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro a _
    have hw : weight K (a * b).val = -weight K a.val := weight_neg ne _
    have hu : F.shuffle (π * F.patch c (a*b).val) y = F.shuffle (π * F.patch c a.val) y := by
      change F.shuffle (π * F.patch c (a.val * swap i j)) y = _
      rw [patch_mul,← mul_assoc,shuffle_mul,F.exchange y c hij]
    simp only [hw,Matrix.smul_apply,smul_eq_mul,shuffler,MonoidHom.coe_mk,OneHom.coe_mk,
      Matrix.of_apply,hu,neg_mul,add_neg_cancel]
  · intro a _ _ he
    exact hb (mul_left_cancel (he.trans (mul_one a).symm))
  intro a _
  change a * b * b = a
  rw [mul_assoc,hsq,mul_one]

def score (π : F.Shuffles) := ∑ c, (beforePerm (π c)).card

theorem lower_score (π : F.Shuffles) (c : Fin F.factors)
    (s : Finset (Fin (F.size c)))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i < j → π c j < π c i) (a : supported s) (ha : a ≠ 1) :
    F.score (π * F.patch c a.val) < F.score π := by
  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨c,Finset.mem_univ _,?_⟩
  · by_cases e : b = c
    · subst b
      rw [Pi.mul_apply,patch,Pi.mulSingle_eq_same]
      exact (lex_lt (lex_drop hd a ha)).le
    rw [Pi.mul_apply,patch,Pi.mulSingle_eq_of_ne e,mul_one]
  rw [Pi.mul_apply,patch,Pi.mulSingle_eq_same]
  exact lex_lt (lex_drop hd a ha)

end Frame
end Permutation
end LeanK6.IntegralTensors
