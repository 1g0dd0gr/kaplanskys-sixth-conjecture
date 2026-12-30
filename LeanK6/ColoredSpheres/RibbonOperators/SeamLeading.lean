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

public import LeanK6.ColoredSpheres.RibbonOperators.SeamBalance
public import LeanK6.ColoredSpheres.RibbonOperators.SeamConjugate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5800

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral DiskBraids
open Module Coalgebra HopfAlgebra TensorProduct
open scoped Classical

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} (C : I → Label k J) (T : Crossing k J)

local notation "S" => antipode k (A:=J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

def seamJoin (p q : List I) : invSpace (pair (A p) (A q)) ≃ₗ[k] invSpace (A (p++q)) :=
  onInvEquiv _ _ _ (join_equiv C p q)

theorem seamJoin_apply (p q : List I) (z : invSpace (pair (A p) (A q))) :
    (seamJoin C p q z).val = joinOf C p q z.val := rfl

theorem leading_on_join (p q : List I) (r : ℕ) (z : invSpace (pair (A p) (A q))) :
    (((artinOf C T (p++q) (cut (p++q) 0 p.length))^r) (seamJoin C p q z)).val =
      joinOf C p q (((whole C T p).toLinearMap^r).rTensor (U q) z.val) := by
  have h := ((tracks_whole C T p).suffix q
    (show p.length ≤ (p++q).length by simp) rfl rfl).power r
  rw [pad_twist (show p.length ≤ (p++q).length by simp) 0 p.length (by omega),
    ← mapJoin_pow] at h
  rw [show (LinearEquiv.refl k (U q))^r = LinearEquiv.refl k (U q) from one_pow r] at h
  rw [← map_pow]
  refine (h.artin (g := (cut (p++q) 0 p.length)^r) _).trans ?_
  rw [seamJoin_apply,mapJoin,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  have hpow : ((whole C T p)^r).toLinearMap = (whole C T p).toLinearMap^r :=
    map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R:=k) (M:=U p))
      (whole C T p) r
  rw [← hpow]
  rfl

theorem whole_twist_power (hs : Function.Involutive S) {r : ℕ}
    (hf : ∀ i, ((C i).act T.curl)^r = 1) (p : List I) :
    (whole C T p).toLinearMap^r = ((A p) T.twist)^r := by
  have move : Commute ((A p) T.twist) (whole C T p).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact ((whole_walk C T p).equiv T.twist x).symm
  have pairwise : Commute ((A p) T.twist) (strandCurl C T p) := by
    rw [← whole_balance C T hs]
    exact Commute.mul_right (show Commute ((A p) T.twist) ((A p) T.curl) from
      (T.twist_commute hs T.curl).map (A p)) move
  have eq : (whole C T p).toLinearMap = (A p) T.twist * strandCurl C T p := by
    rw [← whole_balance C T hs,← mul_assoc,← map_mul,T.twist_curl hs,map_one,one_mul]
  rw [eq,pairwise.mul_pow,strandCurl_pow C T hf,mul_one]

theorem leading_of_seam (hs : Function.Involutive S) {r : ℕ}
    (hf : ∀ i, ((C i).act T.curl)^r = 1)
    (p q : List I)
    (hc : ∀ z : invSpace (pair (A p) (A q)),
      (((A p) T.twist)^r).rTensor (U q) z.val = z.val) :
    (artinOf C T (p++q) (cut (p++q) 0 p.length))^r = 1 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (seamJoin C p q).surjective z
  apply Subtype.ext
  rw [leading_on_join,whole_twist_power C T hs hf,hc,one_apply_eq_self,seamJoin_apply]

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
