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

public import LeanK6.ColoredSpheres.RibbonOperators.Whole

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Padded actions of cluster twists and adjacent double crossings -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

local notation "S" => antipode k (A:=J)
variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)


open DiskBraids

def barePair (m l a b : ℕ) : DiskBraids.Disk m :=
  twist m l (a+b) * (twist m (l+a) b)⁻¹ * (twist m l a)⁻¹

theorem up_pair (m l a b : ℕ) :
    up m (barePair m l a b) = barePair (m+1) (l+1) a b := by
  simp only [barePair,map_inv,map_mul,up_twist,Nat.succ_add]

theorem pad_pair {m n : ℕ} (h : m ≤ n) (l a b : ℕ) (hle : l+a+b ≤ m) :
    pad h (barePair m l a b) = barePair n l a b := by
  rw [barePair,barePair,map_mul,map_mul,map_inv,map_inv,pad_twist _ _ _ (by omega),
    pad_twist _ _ _ (by omega),pad_twist _ _ _ (by omega)]

variable {C T} {p : List I} {f : (wordOf C p).X ≃ₗ[k] (wordOf C p).X}
  {m l a b : ℕ}

theorem Tracks.padLeft (A : ∀ m : ℕ, ℕ → DiskBraids.Disk m)
    (hA : ∀ n t, up n (A n t) = A (n+1) (t+1))
    (hf : Tracks C T (A p.length l) f) (q : List I) :
    Tracks C T (A (q++p).length (q.length+l)) (mapJoin C (LinearEquiv.refl k (U q)) f) := by
  induction q with
  | nil => rw [mapJoin_nil,List.length_nil,zero_add]; exact hf
  | cons i q ih =>
    rw [← inside_refl C i q,mapJoin_cons]
    have h := ih.push i rfl
    rw [hA] at h
    rw [List.length_cons,Nat.succ_add]
    exact h

theorem Tracks.preTwist (hf : Tracks C T (twist p.length l a) f) (q : List I) :
    Tracks C T (twist (q++p).length (q.length+l) a)
      (mapJoin C (LinearEquiv.refl k (U q)) f) :=
  Tracks.padLeft (l:=l) (fun m t => twist m t a) (fun _ _ => up_twist _ _ _) hf q

theorem Tracks.prePair (hf : Tracks C T (barePair p.length l a b) f) (q : List I) :
    Tracks C T (barePair (q++p).length (q.length+l) a b)
      (mapJoin C (LinearEquiv.refl k (U q)) f) :=
  Tracks.padLeft (l:=l) (fun m t => barePair m t a b) (fun _ _ => up_pair _ _ _ _) hf q

theorem Tracks.postTwist (hf : Tracks C T (twist p.length l a) f) (q : List I) (h : l+a ≤ p.length) :
    Tracks C T (twist (p++q).length l a) (mapJoin C f (LinearEquiv.refl k (U q))) := by
  have H := hf.suffix q (show p.length ≤ (p++q).length by simp) rfl rfl
  rwa [pad_twist _ _ _ h] at H

theorem Tracks.postPair (hf : Tracks C T (barePair p.length l a b) f) (q : List I)
    (h : l+a+b ≤ p.length) :
    Tracks C T (barePair (p++q).length l a b) (mapJoin C f (LinearEquiv.refl k (U q))) := by
  have H := hf.suffix q (show p.length ≤ (p++q).length by simp) rfl rfl
  rwa [pad_pair _ _ _ _ h] at H

variable (C T)

def doubleCross (q s : List I) : U (q++s) ≃ₗ[k] U (q++s) :=
  (mapJoin C (whole C T q).symm (whole C T s).symm).trans (whole C T (q++s))

theorem tracks_pair (q s : List I) :
    Tracks C T (barePair (q++s).length 0 q.length s.length) (doubleCross C T q s) := by
  have h₁ := (tracks_whole C T q).postTwist s (by simp)
  have h₂ := (tracks_whole C T s).preTwist q
  have h₃ := tracks_whole C T (q++s)
  have H := h₁.inv.cat (h₂.inv.cat h₃)
  rw [show q.length + 0 = 0 + q.length by omega] at H
  have h : doubleCross C T q s =
      ((mapJoin C (whole C T q) (LinearEquiv.refl k (U s))).symm.trans
        ((mapJoin C (LinearEquiv.refl k (U q)) (whole C T s)).symm.trans (whole C T (q++s)))) := by
    apply join_eq C (p:=q) (r:=s)
    intro x y
    simp only [doubleCross,LinearEquiv.trans_apply,← mapJoin_inv,mapJoin_tmul,
      LinearEquiv.refl_symm,LinearEquiv.refl_apply]
  rw [barePair,h]
  convert H using 2
  simp only [List.length_append]

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


