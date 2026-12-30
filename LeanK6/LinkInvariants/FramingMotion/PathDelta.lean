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

public import LeanK6.LinkInvariants.FramingMotion.Hemisphere

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.FramingMotion
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function

local notation "J" => unitInterval

def pathDelta (f : J → ℂ) : ℂ := by
  classical
  exact if h : ∃ p : J → ℂ, Continuous p ∧ ∀ t, Complex.exp (p t) = f t
    then h.choose 1 - h.choose 0 else 0

def turnIndex (z : ℂ) : ℤ := by
  classical
  exact if h : ∃ k, logTurn k = z then h.choose else 0

theorem logTurn_turnIndex {z : ℂ} (hz : Complex.exp z = 1) : logTurn (turnIndex z) = z := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hz
  have h : ∃ m, logTurn m = z := ⟨k,hk.symm⟩
  rw [turnIndex,dite_eq_left h]
  exact h.choose_spec

variable {f g p : J → ℂ}

theorem pathDelta_eq (hp : Continuous p) (he : ∀ u, Complex.exp (p u) = f u) :
    pathDelta f = p 1 - p 0 := by
  have h : ∃ p : J → ℂ, Continuous p ∧ ∀ u, Complex.exp (p u) = f u := ⟨p,hp,he⟩
  rw [pathDelta,dite_eq_left h]
  obtain ⟨j,hj⟩ := log_difference h.choose_spec.1 hp
    (fun u => (h.choose_spec.2 u).trans (he u).symm)
  rw [hj,hj,add_sub_add_right_eq_sub]

theorem path_lift (hf : Continuous f) (hn : ∀ u, f u ≠ 0) :
    ∃ p : J → ℂ, Continuous p ∧ ∀ u, Complex.exp (p u) = f u := by
  let _ : ContractibleSpace J := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace J := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact log_lift hf hn

theorem exp_pathDelta (hf : Continuous f) (hn : ∀ u, f u ≠ 0) :
    Complex.exp (pathDelta f) = f 1 / f 0 := by
  obtain ⟨p,hp,he⟩ := path_lift hf hn
  rw [pathDelta_eq hp he,Complex.exp_sub,he,he]

theorem pathDelta_mul (hf : Continuous f) (hn : ∀ u, f u ≠ 0)
    (hg : Continuous g) (hm : ∀ u, g u ≠ 0) :
    pathDelta (fun u => f u * g u) = pathDelta f + pathDelta g := by
  obtain ⟨p,hp,he⟩ := path_lift hf hn
  obtain ⟨q,hq,hj⟩ := path_lift hg hm
  rw [pathDelta_eq hp he,pathDelta_eq hq hj,pathDelta_eq (p := fun u => p u + q u)
    (hp.add hq) (fun u => by rw [Complex.exp_add,he,hj])]
  abel

theorem rectangle_delta {F : J → J → ℂ} (hF : Continuous (uncurry F)) (hn : ∀ u t, F u t ≠ 0)
    {p q : J → ℂ} (hp : Continuous p) (hq : Continuous q)
    (he : ∀ t, Complex.exp (p t) = F 0 t) (hj : ∀ t, Complex.exp (q t) = F 1 t) :
    q 1 - p 1 - pathDelta (fun u => F u 1) = q 0 - p 0 - pathDelta (fun u => F u 0) := by
  let _ : ContractibleSpace J := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace J := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L,hL,hE⟩ := log_lift hF (fun x => hn x.1 x.2)
  have hd (t : J) : pathDelta (fun u => F u t) = L (1,t) - L (0,t) :=
    pathDelta_eq (p := fun u => L (u,t)) (hL.comp (continuous_id.prodMk continuous_const))
      (fun u => hE (u,t))
  obtain ⟨k,hk⟩ := log_difference hp (q := fun t => L (0,t))
    (hL.comp (continuous_const.prodMk continuous_id)) (fun t => (he t).trans (hE (0,t)).symm)
  obtain ⟨l,hl⟩ := log_difference hq (q := fun t => L (1,t))
    (hL.comp (continuous_const.prodMk continuous_id)) (fun t => (hj t).trans (hE (1,t)).symm)
  rw [hd,hd,hk,hk,hl,hl]
  abel

def poleIndex (d : J → E3) : ℤ :=
  turnIndex (pathDelta (fun u => horizontalRatio (d u)) - principalRatio (d 1) + principalRatio (d 0))

theorem logTurn_poleIndex {d : J → E3} (hd : Continuous d) (hn : ∀ u, d u ≠ 0)
    (hy : ∀ u, d u 1 = 0) (h₀ : Nonvertical (d 0)) (h₁ : Nonvertical (d 1)) :
    logTurn (poleIndex d) =
      pathDelta (fun u => horizontalRatio (d u)) - principalRatio (d 1) + principalRatio (d 0) := by
  apply logTurn_turnIndex
  have hne (u : J) := horizontalRatio_ne (hn u) (hy u)
  rw [Complex.exp_add,Complex.exp_sub,exp_pathDelta (continuous_horizontalRatio hd hn hy) hne,
    exp_principalRatio h₀ (hy 0),exp_principalRatio h₁ (hy 1)]
  field_simp [hne]

end LeanK6.Divisibility.FramingMotion
