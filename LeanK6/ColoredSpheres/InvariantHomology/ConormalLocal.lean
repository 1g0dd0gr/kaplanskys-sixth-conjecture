/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Locality of the conormal module under the two braidings.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.ConormalAct
public import LeanK6.ColoredSpheres.RibbonOperators.Balance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

/-- If the twists of both the algebra and the module are trivial, balancing
identifies the double braiding followed by the action with the action. -/
theorem RightAction.local_of_balance {A U : Type*} [Ring A] [Algebra k A]
    [AddCommGroup U] [Module k U]
    {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U}
    {T : Crossing k J} (M : RightAction ρ α)
    (hs : Function.Involutive (antipode k (A:=J))) (hU : α T.curl = 1)
    (hA : ρ T.curl = 1) : M.Local T := by
  have equiv : Equivariant (pair α ρ) α (TensorProduct.lift M.act) := by
    intro g z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul u a =>
      rw [pair_apply α ρ (ℛ k g), map_sum,TensorProduct.lift.tmul,M.compat]
      simp only [TensorProduct.lift.tmul]
  have trivial (z : U ⊗[k] A) : pairAction α ρ (T.curl ⊗ₜ[k] T.curl) z = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul u a => rw [pairAction_tmul,hU,hA,one_apply_eq_self,one_apply_eq_self]
  intro z
  have h := equiv T.curl (T.fullTurn α ρ z)
  rw [hU,one_apply_eq_self,pair_eq,T.fullTurn_eq,← mul_apply_eq_comp,
    ← map_mul,T.curl_comul hs,trivial] at h
  rw [T.fullTurn_eq]
  exact h.symm

namespace Conormal
variable {F A : Type*} [Ring F] [Algebra k F] [Ring A] [Algebra k A]
  {σ : J →ₐ[k] Module.End k F} {ρ : J →ₐ[k] Module.End k A} {T : Crossing k J}
  (q : F →ₐ[k] A)
variable (hq : Function.Surjective q)
variable (he : Equivariant σ ρ q.toLinearMap) (hm : MultActionCompat σ)

/-- For every equivariant quotient F → A, the conormal space carries the
structure of a right A-module in Rep J. -/
def moduleAction : RightAction ρ (rep q he hm) where
  act := act q hq
  unit z := by
    obtain ⟨x,hx⟩ := (square q).mkQ_surjective z
    change cls q x = z at hx
    rw [← hx,← map_one q,act_cls]
    apply congrArg (cls q)
    exact Subtype.ext (by rw [right_val,mul_one])
  assoc z a b := by
    obtain ⟨x,hx⟩ := (square q).mkQ_surjective z
    change cls q x = z at hx
    obtain ⟨y,rfl⟩ := hq a
    obtain ⟨w,rfl⟩ := hq b
    rw [← hx,← map_mul,act_cls,act_cls,act_cls]
    apply congrArg (cls q)
    exact Subtype.ext (by rw [right_val,right_val,right_val,mul_assoc])
  compat g z a := by
    obtain ⟨x,hx⟩ := (square q).mkQ_surjective z
    change cls q x = z at hx
    obtain ⟨y,rfl⟩ := hq a
    have hy (h : J) : ρ h (q y) = q (σ h y) := (he h y).symm
    rw [← hx]
    simp only [hy,rep_cls,act_cls,← map_sum]
    apply congrArg (cls q)
    apply (K q).subtype_injective
    rw [map_sum]
    exact hm g x.val y

include hq he in
theorem curl_quotient (hF : σ T.curl = 1) : ρ T.curl = 1 := by
  apply LinearMap.ext
  intro a
  obtain ⟨x,rfl⟩ := hq a
  change ρ T.curl (q.toLinearMap x) = _
  rw [← he,hF]
  rfl

include he hm in
theorem curl_layer (hF : σ T.curl = 1) : rep q he hm T.curl = 1 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (square q).mkQ_surjective z
  change rep q he hm T.curl (cls q x) = cls q x
  rw [rep_cls]
  apply congrArg (cls q)
  exact Subtype.ext (LinearMap.congr_fun hF x.val)

/-- The twist descends to A and to the subquotient K/K². -/
theorem local_of_curl (hs : Function.Involutive (antipode k (A:=J)))
    (hF : σ T.curl = 1) : (moduleAction q hq he hm).Local T :=
  (moduleAction q hq he hm).local_of_balance hs (curl_layer q he hm hF)
    (curl_quotient q hq he hF)

/-- Braided commutativity on F descends directly to the double braiding
identity of the conormal action. This does not require a twist on J. -/
theorem local_action (hb : Channel.Braided σ T) : (moduleAction q hq he hm).Local T := by
  refine (moduleAction q hq he hm).local_iff.mpr ?_
  intro z a
  obtain ⟨x,hx⟩ := (square q).mkQ_surjective z
  change cls q x = z at hx
  obtain ⟨y,rfl⟩ := hq a
  have hy (h : J) : ρ h (q y) = q (σ h y) := (he h y).symm
  rw [← hx]
  simp only [moduleAction,hy,rep_cls,act_cls,← map_sum]
  apply congrArg (cls q)
  apply (K q).subtype_injective
  simp only [map_sum]
  exact Channel.sum_turn σ T hb x.val y

end Conormal
end Divisibility.InvariantHomology
