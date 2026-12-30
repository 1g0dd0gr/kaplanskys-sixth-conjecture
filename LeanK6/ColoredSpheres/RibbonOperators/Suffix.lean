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

public import LeanK6.ColoredSpheres.RibbonOperators.Concat
public import LeanK6.ColoredSpheres.RibbonOperators.Pad

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Braid realization commutes with appending fixed words -/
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

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids
variable {p q r : List I}

theorem mapJoin_front (i j : I) (p r : List I) :
    mapJoin C (front C T i j p) (LinearEquiv.refl k (U r)) = front C T i j (p++r) := by
  apply join_eq C (p:=i::j::p) (r:=r)
  intro x y
  change (C i).X ⊗[k] ((C j).X ⊗[k] U p) at x
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,hx,hz]
  | tmul x z =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,hz,hw]
    | tmul z w =>
      rw [mapJoin_tmul,front_apply,join_cons,join_cons]
      erw [front_apply C T i j (p++r) x z (joinOf C p r (w ⊗ₜ[k] y))]
      simp only [TensorProduct.sum_tmul,map_sum,LinearEquiv.refl_apply]
      rfl

theorem edge_suffix (i : ℕ) (p r : List I) (hi : i+1 < p.length) :
    Tracks C T (gen (p++r).length i)
      (mapJoin C (edge C T i p) (LinearEquiv.refl k (U r))) := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] => simp at hi
    | [_] => simp at hi
    | a::b::p =>
      rw [edge,mapJoin_front]
      exact track_edge C T 0 (p:=a::b::(p++r)) rfl
  | succ i ih =>
    cases p with
    | nil => simp at hi
    | cons a p =>
      rw [edge,mapJoin_cons]
      have H := (ih p (by simp only [List.length_cons] at hi; omega)).push a rfl
      rw [up_gen] at H
      exact H

variable {C T} {m n' : ℕ}
theorem Tracks.suffix {g : DiskBraids.Disk m} {f : U p ≃ₗ[k] U q}
    (hf : Tracks C T g f) (r : List I) (h : m ≤ n') (hp : p.length = m)
    (hr : (p++r).length = n') :
    Tracks C T (pad h g) (mapJoin C f (LinearEquiv.refl k (U r))) := by
  induction g using disk_induction generalizing p q with
  | one =>
    have he := hf.labels
    rw [map_one,Equiv.Perm.one_apply] at he
    subst q
    rw [hf.unique (track_refl C T m p),mapJoin_refl,map_one]
    exact track_refl C T _ _
  | atom i =>
    by_cases hi : i+1 < m
    · have he := hf.labels
      rw [shuffle_gen,switch_apply,ite_eq_left hp] at he
      subst q
      rw [hf.unique (track_edge C T i hp),pad_gen h i hi]
      subst n'
      exact edge_suffix C T _ _ _ (hp.symm ▸ hi)
    · rw [(relations m).small i (by omega)] at hf ⊢
      have he := hf.labels
      rw [map_one,Equiv.Perm.one_apply] at he
      subst q
      rw [hf.unique (track_refl C T m p),mapJoin_refl,map_one]
      exact track_refl C T _ _
  | inv g ih =>
    have hq := (hf.walk hp).perm.length_eq
    have hu := ih (show Tracks C T g f.symm by simpa only [inv_inv] using hf.inv) (hq.symm.trans hp) (by simp only [List.length_append] at hr ⊢; omega)
    rw [map_inv]
    rw [← LinearEquiv.symm_symm f,show LinearEquiv.refl k (U r) =
      (LinearEquiv.refl k (U r)).symm by rfl,mapJoin_inv]
    exact hu.inv
  | mul g u ih iu =>
    have hq := hf.labels
    rw [map_mul,Equiv.Perm.mul_apply] at hq
    obtain ⟨a,ha,ha',_⟩ := track_exists C T u hp rfl
    obtain ⟨b,hb,_,_⟩ := track_exists C T g (ha'.perm.length_eq.symm.trans hp) hq
    have hv := ih hb (ha'.perm.length_eq.symm.trans hp)
      (by simp only [List.length_append,shuffle_length] at hr ⊢; exact hr)
    rw [map_mul,hf.unique (ha.cat hb)]
    have hh := (iu ha hp hr).cat hv
    rw [← mapJoin_cat] at hh
    exact hh

theorem Walk.suffix {f : U p ≃ₗ[k] U q} (hf : Walk C T f) (r : List I) :
    Walk C T (mapJoin C f (LinearEquiv.refl k (U r))) := by
  obtain ⟨g,hg⟩ := hf.tracks rfl
  exact (hg.suffix r (show p.length ≤ (p++r).length by simp) rfl rfl).walk rfl

theorem Walk.join {s : List I} {f : U p ≃ₗ[k] U q} {g : U r ≃ₗ[k] U s}
    (hf : Walk C T f) (hg : Walk C T g) : Walk C T (mapJoin C f g) := by
  have h := (hf.suffix r).cat (hg.prefix q)
  rw [← mapJoin_cat] at h
  exact h

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
