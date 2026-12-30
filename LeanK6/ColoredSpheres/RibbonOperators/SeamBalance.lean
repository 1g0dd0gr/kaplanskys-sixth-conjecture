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
public import LeanK6.ColoredSpheres.RibbonOperators.Partner

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} (C : I → Label k J) (T : Crossing k J)

local notation "S" => antipode k (A:=J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

def strandAction : (p : List I) → J →* Module.End k (U p)
  | [] => 1
  | i :: p =>
    { toFun := fun x => TensorProduct.map ((C i).act x) (strandAction p x)
      map_one' := by rw [map_one,map_one,TensorProduct.map_one]
      map_mul' := by intro x y; rw [map_mul,map_mul,TensorProduct.map_mul] }

abbrev strandTwist (p : List I) := strandAction C p T.twist
abbrev strandCurl (p : List I) := strandAction C p T.curl

theorem whole_framed (hs : Function.Involutive S) (p : List I) :
    (whole C T p).toLinearMap * strandTwist C T p = (A p) T.twist := by
  induction p with
  | nil =>
    have h := congrArg (fun x : J => counit (R:=k) x) (T.curl_twist hs)
    rw [Bialgebra.counit_mul,T.counit_curl,one_mul,Bialgebra.counit_one] at h
    apply LinearMap.ext
    intro x
    change k at x
    change x = trivial (k:=k) T.twist x
    rw [trivial_apply,h,one_mul]
  | cons i p ih =>
    apply TensorProduct.ext'
    intro x y
    have eq := LinearMap.congr_fun ih y
    change whole C T p (strandTwist C T p y) = (A p) T.twist y at eq
    change T.fullTurn (C i).act (A p) ((C i).act T.twist x ⊗ₜ[k]
      whole C T p (strandTwist C T p y)) = _
    rw [eq,T.fullTurn_twist _ _ hs,TensorProduct.map_tmul,
      ← mul_apply_eq_comp,← map_mul,T.curl_twist hs,map_one,one_apply_eq_self,
      ← mul_apply_eq_comp,← map_mul,T.curl_twist hs,map_one,one_apply_eq_self]
    rfl

theorem whole_balance (hs : Function.Involutive S) (p : List I) :
    (A p) T.curl * (whole C T p).toLinearMap = strandCurl C T p := by
  have e := congrArg (fun f : Module.End k (U p) => (A p) T.curl * (f * strandCurl C T p))
    (whole_framed C T hs p)
  dsimp only [strandCurl,strandTwist] at e
  rw [mul_assoc (whole C T p).toLinearMap,← map_mul,T.twist_curl hs,map_one,mul_one,
    ← mul_assoc ((A p) T.curl) ((A p) T.twist),← map_mul,T.curl_twist hs,map_one,one_mul] at e
  exact e

theorem strandCurl_pow {r : ℕ} (h : ∀ i, ((C i).act T.curl)^r = 1) (p : List I) :
    (strandCurl C T p)^r = 1 := by
  induction p with
  | nil => exact one_pow r
  | cons i p ih =>
    change (TensorProduct.map ((C i).act T.curl) (strandCurl C T p))^r = 1
    rw [TensorProduct.map_pow,h,ih,TensorProduct.map_one]

end LeanK6.ColoredSpheres.Braid.RibbonOperators
