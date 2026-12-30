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

public import LeanK6.ColoredSpheres.RibbonOperators.WordPivot
public import LeanK6.ColoredSpheres.RibbonOperators.Torsion
public import LeanK6.ColoredSpheres.RibbonOperators.Finite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Scalars of all outer relators under a common marking -/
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
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids
def basedTwist (p : List I) (h : DiskBraids.Disk p.length) (l t : ℕ) : colored p :=
  ⟨h⁻¹ * twist p.length l t * h, ordered_le p (by
    simpa only [inv_inv] using (orderedNormal (m := p.length)).conj_mem _ (twist_pure p.length l t) h⁻¹)⟩

theorem complement_tracks {m : ℕ} (i : I) (q : List I) (he : (i::q).length = m) :
    Tracks C T (twist m 1 (m-1)) (inside C i (whole C T q)) := by
  subst m
  have h := (tracks_whole C T q).push i rfl
  rw [up_twist] at h
  exact h

theorem based_scalar {p q : List I} {g : DiskBraids.Disk p.length}
    {f : U p ≃ₗ[k] U q} {u : U q ≃ₗ[k] U q} {a : k}
    (hf : Tracks C T g f) {l t : ℕ} (hu : Tracks C T (twist p.length l t) u)
    (hs : ∀ z : invSpace (A q), u z.val = a • z.val) :
    artinOf C T p (basedTwist p g l t) = a • 1 := by
  have hh := hf.cat (hu.cat hf.inv)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (artinOf C T p (basedTwist p g l t) x).val = a • x.val
  rw [hh.artin (g:=basedTwist p g l t),LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  have ht := hs (onInvEquiv _ _ f (hf.walk rfl).equiv x)
  rw [onInvEquiv_val] at ht
  rw [ht,map_smul,LinearEquiv.symm_apply_apply]

theorem omitted_scalar (hs : Function.Involutive S) (p : List (Fin n))
    (g : DiskBraids.Disk p.length) (hp : 0 < p.length) :
    ∃ a : k, artinAction e T p (basedTwist p g 1 (p.length-1)) = a • 1 := by
  have he := shuffle_length g p
  generalize hq : shuffle p.length g p = q at he
  cases q with
  | nil => simp at he; omega
  | cons i q =>
    obtain ⟨f,hf,_,_⟩ := track_exists (letter e) T g rfl hq
    obtain ⟨a,ha⟩ := inner_complement e T hs i q
    exact ⟨a,based_scalar (letter e) T hf (complement_tracks (letter e) T i q he) ha⟩

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
