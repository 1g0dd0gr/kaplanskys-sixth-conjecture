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
public import LeanK6.ColoredSpheres.RelativeHomology.Slide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Balancing and projective triviality of outer twists -/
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
theorem twist_counit (hs : Function.Involutive S) : counit (R:=k) T.twist = 1 := by
  have h := congrArg (fun x : J => counit (R:=k) x) (T.curl_twist hs)
  simpa only [Bialgebra.counit_mul,T.counit_curl,one_mul,Bialgebra.counit_one] using h

theorem whole_step (hs : Function.Involutive S) (i : I) (p : List I) (x : (C i).X) (z : U p) :
    whole C T (i::p) (x ⊗ₜ[k] z) =
      (A (i::p)) T.twist ((C i).act T.curl x ⊗ₜ[k] (A p) T.curl (whole C T p z)) := by
  change T.fullTurn (C i).act (A p) (x ⊗ₜ[k] whole C T p z) = _
  rw [T.fullTurn_twist _ _ hs,TensorProduct.map_tmul]
  rfl

theorem whole_pivot (hs : Function.Involutive S)
    (h : ∀ i, ∃ t : k, (C i).act T.curl = t • 1) (p : List I) :
    ∃ t : k, ∀ z, whole C T p z = t • (A p) T.twist z := by
  induction p with
  | nil =>
    refine ⟨1,fun z => ?_⟩
    change k at z
    change z = (1:k) • trivial (k:=k) T.twist z
    rw [one_smul,trivial_apply,twist_counit T hs,one_mul]
  | cons i p ih =>
    obtain ⟨t,ht⟩ := h i
    obtain ⟨u,hu⟩ := ih
    refine ⟨t*u,fun z => ?_⟩
    change (C i).X ⊗[k] U p at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]
    | tmul x y =>
      rw [whole_step C T hs,ht,hu,map_smul,← mul_apply_eq_comp,← map_mul,T.curl_twist hs,
        map_one,one_apply_eq_self,LinearMap.smul_apply,one_apply_eq_self,
        TensorProduct.smul_tmul_smul,map_smul]

theorem whole_scalar (hs : Function.Involutive S) (p : List (Fin n)) :
    ∃ t : k, ∀ z, whole (letter e) T p z = t • (word e p).act T.twist z :=
  whole_pivot (letter e) T hs (fun i => T.simple_scalar e i hs) p

theorem full_scalar (hs : Function.Involutive S) (p : List (Fin n)) :
    ∃ t : k, artinAction e T p (DiskBraids.full p) = t • 1 := by
  obtain ⟨t,ht⟩ := whole_scalar e T hs p
  refine ⟨t,?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (artinOf (letter e) T p (DiskBraids.full p) x).val = t • x.val
  rw [(tracks_whole (letter e) T p).artin (g:=DiskBraids.full p),ht,LeanK6.ColoredSpheres.Braid.RibbonOperators.inv_apply,
    twist_counit T hs,one_smul]

theorem inner_complement (hs : Function.Involutive S) (i : Fin n) (p : List (Fin n)) :
    ∃ t : k, ∀ z : invSpace (word e (i::p)).act,
      inside (letter e) i (whole (letter e) T p) z.val = t • z.val := by
  obtain ⟨a,ha⟩ := whole_scalar e T hs p
  obtain ⟨b,hb⟩ := (T.reverse hs).simple_scalar e i hs
  have hb' : simple e i (S T.twist) = b • 1 := by
    rw [Crossing.twist,← T.antipode_reverse_curl hs,hs]
    exact hb
  let X := Fin (d i) → k
  let Y := (word e p).X
  have hf (z : X ⊗[k] Y) : inside (letter e) i (whole (letter e) T p) z =
      a • ((word e p).act T.twist).lTensor X z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]
    | tmul x y =>
      change x ⊗ₜ[k] whole (letter e) T p y = _
      rw [ha,LinearMap.lTensor_tmul,TensorProduct.tmul_smul]
  refine ⟨a*b,fun z => ?_⟩
  rw [hf,← slide (simple e i) (word e p).act T.twist z.val z.property,hb',mul_smul]
  congr 1
end RibbonOperators
end LeanK6.ColoredSpheres.Braid

