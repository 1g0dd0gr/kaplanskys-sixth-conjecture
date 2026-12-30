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
public import LeanK6.ColoredSpheres.RibbonOperators.SeamTorsion
public import LeanK6.ColoredSpheres.RelativeHomology.Ordered

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The colored Artin action factors through the rooted quotient
-/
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
open LeanK6.PeriodMaps
variable (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J))) {r : ℕ} (hr : T.curl ^ r = 1)

include hs hr in
theorem leading_power (p q : List I) :
    Tracks C T ((twist (p++q).length 0 p.length)^r) (LinearEquiv.refl k (U (p++q))) := by
  have h := ((tracks_whole C T p).suffix q
    (show p.length ≤ (p++q).length by simp) rfl rfl).power r
  rw [pad_twist (show p.length ≤ (p++q).length by simp) 0 p.length (by omega),← mapJoin_pow,whole_pow C T hs hr] at h
  rw [show (LinearEquiv.refl k (U q))^r = LinearEquiv.refl k (U q) from one_pow r] at h
  change Tracks C T ((twist (p++q).length 0 p.length)^r) (mapJoin C (LinearEquiv.refl k (U p)) (LinearEquiv.refl k (U q))) at h
  rw [mapJoin_refl] at h
  exact h

include hs hr in
theorem twist_power (p : List I) (l t : ℕ) (h : l+t ≤ p.length) :
    Tracks C T ((twist p.length l t)^r) (LinearEquiv.refl k (U p)) := by
  induction l generalizing p with
  | zero =>
    have h' := leading_power C T hs hr (p.take t) (p.drop t)
    rw [List.length_take,Nat.min_eq_left (by omega),List.take_append_drop] at h'
    exact h'
  | succ l ih =>
    cases p with
    | nil => simp at h
    | cons i p =>
      have h' := (ih p (by simp only [List.length_cons] at h; omega)).push i rfl
      rw [map_pow,up_twist,inside_refl] at h'
      exact h'

include hs hr in
theorem twist_power_of_length {m : ℕ} {p : List I} (hp : p.length = m) (l t : ℕ)
    (h : l+t ≤ m) :
    Tracks C T ((twist m l t)^r) (LinearEquiv.refl k (U p)) := by
  subst m; exact twist_power C T hs hr p l t h

include hs hr in
theorem turn_power (p : List I) (g : colored p) (hg : g ∈ turns p) :
    Tracks C T (g.val^r) (LinearEquiv.refl k (U p)) := by
  obtain ⟨a,l,t,ht,hg⟩ := hg
  obtain ⟨f,hf,_,_⟩ := track_exists C T a (p:=p) rfl rfl
  have hw := twist_power_of_length C T hs hr (shuffle_length a p) l t ht
  have he : (a⁻¹ * twist p.length l t * a)^r = a⁻¹ * (twist p.length l t)^r * a := by
    simpa only [MulAut.conj_apply,inv_inv] using
      (map_pow (MulAut.conj a⁻¹) (twist p.length l t) r).symm
  rw [hg,he]
  intro x
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hf,hw,
    LinearEquiv.refl_apply,← hf x,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
  rfl

include hs hr in
theorem artinOf_pow (p : List I) (g : colored p) (hg : g ∈ turns p) :
    (artinOf C T p g)^r = 1 := by
  rw [← map_pow]
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((turn_power C T hs hr p g hg).artin (g:=g^r) x)

include hs hr in
theorem artinAction_pow (p : List (Fin n)) (g : colored p) (hg : g ∈ turns p) :
    (artinAction e T p g)^r = 1 := artinOf_pow_of_split (letter e) T e hs hr p g hg

include hs hr in
theorem artin_kernel (p : List (Fin n)) :
    OrderedPowers.colored (turns p) r ≤ (artinAction e T p).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g,hg,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change artinAction e T p (g^r) = 1
  rw [map_pow]
  exact artinAction_pow e T hs hr p g hg

def rootedAction (p : List (Fin n)) :
    (colored p ⧸ OrderedPowers.colored (turns p) r) →* Module.End k (invSpace (word e p).act) :=
  QuotientGroup.lift _ _ (artin_kernel e T hs hr p)

theorem rootedAction_mk (p : List (Fin n)) (g : colored p) :
    rootedAction e T hs hr p (QuotientGroup.mk' _ g) = artinAction e T p g :=
  QuotientGroup.lift_mk _ _ _

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
