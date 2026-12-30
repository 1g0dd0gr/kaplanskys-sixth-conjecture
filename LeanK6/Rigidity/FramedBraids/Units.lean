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

public import LeanK6.Rigidity.FramedBraids.Action
public import LeanK6.ColoredSpheres.RibbonOperators.TwistOrders
public import LeanK6.ColoredSpheres.RibbonOperators.Loops
public import LeanK6.Rigidity.PeriodMaps.Units
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid LeanK6.GroundField
open Module Coalgebra HopfAlgebra
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

section Spectrum
variable {α k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (p : List α) (θ : α → kˣ) (ρ : DiskBraids.colored p →* End k V)

theorem framedAction_units (r : ℕ) (hr : 0 < r) (h : ∀ i, θ i ^ r = 1)
    (u : ∀ b z, Module.End.HasEigenvalue (ρ b) z → z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹)
    (g : Γ p) (z : k) (hz : Module.End.HasEigenvalue (framedAction p θ ρ g) z) :
    z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  obtain ⟨b,c,hc,eq⟩ := framedAction_scalar p θ ρ r h g
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have he := hv.apply_eq_smul
  rw [eq,LinearMap.smul_apply] at he
  have he' := congrArg (fun v : V => c.val⁻¹ • v) he
  change c.val⁻¹ • (c.val • ρ b v) = c.val⁻¹ • (z • v) at he'
  rw [smul_smul,inv_mul_cancel₀ c.ne_zero,one_smul,smul_smul] at he'
  obtain ⟨wn,wi,win⟩ := u b (c.val⁻¹*z)
    (End.hasEigenvalue_of_hasEigenvector (x:=v) ⟨End.mem_eigenspace_iff.mpr he', hv.2⟩)
  have cp : c.val ^ r = 1 := congrArg Units.val hc
  have ip : (c.val⁻¹)^r = 1 := by rw [inv_pow,cp,inv_one]
  have ci : IsIntegral ℤ c.val := IsIntegral.of_pow hr (by rw [cp]; exact isIntegral_one)
  have cii : IsIntegral ℤ c.val⁻¹ := IsIntegral.of_pow hr (by rw [ip]; exact isIntegral_one)
  have z_eq : c.val * (c.val⁻¹*z) = z := by rw [←mul_assoc,mul_inv_cancel₀ c.ne_zero,one_mul]
  rw [←z_eq]
  refine ⟨mul_ne_zero c.ne_zero wn,ci.mul wi,?_⟩
  rw [mul_inv_rev]
  exact win.mul cii
end Spectrum

section RibbonColor
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J)))

theorem simple_smul_injective (i : Fin n) :
    Function.Injective (fun c : k => c • (1 : End k (RibbonOperators.letter e i).X)) := by
  intro a b h
  let j : Fin (d i) := ⟨0,NeZero.pos _⟩
  have t := congrArg (fun f : End k (RibbonOperators.letter e i).X => f (fun _ => 1) j) h
  change a * (1 : k) = b * 1 at t
  simpa only [mul_one] using t

def curlEigen (i : Fin n) : k := (T.simple_scalar e i hs).choose

theorem curlEigen_eq (i : Fin n) :
    (RibbonOperators.letter e i).act T.curl = curlEigen e T hs i • 1 :=
  (T.simple_scalar e i hs).choose_spec

theorem curlEigen_ne_zero (i : Fin n) : curlEigen e T hs i ≠ 0 := by
  have h := congrArg (RibbonOperators.letter e i).act (T.curl_twist hs)
  rw [map_mul,map_one,curlEigen_eq e T hs i,smul_mul_assoc,one_mul] at h
  intro z
  rw [z,zero_smul] at h
  have e' : (0:k) = 1 := simple_smul_injective e i (by simp only [zero_smul,one_smul]; exact h)
  exact zero_ne_one e'

def curlUnit (i : Fin n) : kˣ := Units.mk0 (curlEigen e T hs i) (curlEigen_ne_zero e T hs i)
def twistUnit (i : Fin n) : kˣ := (curlUnit e T hs i)⁻¹

theorem curlUnit_eq (i : Fin n) :
    (RibbonOperators.letter e i).act T.curl = (curlUnit e T hs i).val • 1 :=
  curlEigen_eq e T hs i

theorem twistUnit_eq (i : Fin n) :
    (RibbonOperators.letter e i).act T.twist = (twistUnit e T hs i).val • 1 := by
  have h := congrArg (RibbonOperators.letter e i).act (T.curl_twist hs)
  rw [map_mul,map_one,curlUnit_eq e T hs i,smul_mul_assoc,one_mul] at h
  have r := congrArg (fun X : End k (RibbonOperators.letter e i).X => (curlUnit e T hs i).val⁻¹ • X) h
  change (curlUnit e T hs i).val⁻¹ • ((curlUnit e T hs i).val • (RibbonOperators.letter e i).act T.twist) = _ at r
  rwa [smul_smul,inv_mul_cancel₀ (curlUnit e T hs i).ne_zero,one_smul] at r

theorem curlUnit_power {r : ℕ} (hr : T.curl ^ r = 1) (i : Fin n) :
    (curlUnit e T hs i)^r = 1 := by
  have h := congrArg (RibbonOperators.letter e i).act hr
  rw [map_pow,map_one,curlUnit_eq e T hs i,smul_pow,one_pow] at h
  apply Units.ext
  change (curlUnit e T hs i).val^r = 1
  exact simple_smul_injective e i (h.trans (one_smul k (1 : End k (RibbonOperators.letter e i).X)).symm)

theorem twistUnit_power {r : ℕ} (hr : T.curl ^ r = 1) (i : Fin n) :
    (twistUnit e T hs i)^r = 1 := by
  rw [twistUnit,inv_pow,curlUnit_power e T hs hr,inv_one]

variable (p : List (Fin n))
abbrev CurlFramed := framedAction p (curlUnit e T hs) (RibbonOperators.artinAction e T p)
abbrev TwistFramed := framedAction p (twistUnit e T hs) (RibbonOperators.artinAction e T p)

theorem curlFramed_units {r : ℕ} (hr : 0 < r) (h : T.curl ^ r = 1)
    (u : ∀ b z, Module.End.HasEigenvalue (RibbonOperators.artinAction e T p b) z →
      z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹)
    (g : Γ p) (z : k) (hz : Module.End.HasEigenvalue (CurlFramed e T hs p g) z) :
    z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ :=
  framedAction_units p (curlUnit e T hs) (RibbonOperators.artinAction e T p) r hr
    (curlUnit_power e T hs h) u g z hz

theorem twistFramed_units {r : ℕ} (hr : 0 < r) (h : T.curl ^ r = 1)
    (u : ∀ b z, Module.End.HasEigenvalue (RibbonOperators.artinAction e T p b) z →
      z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹)
    (g : Γ p) (z : k) (hz : Module.End.HasEigenvalue (TwistFramed e T hs p g) z) :
    z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ :=
  framedAction_units p (twistUnit e T hs) (RibbonOperators.artinAction e T p) r hr
    (twistUnit_power e T hs h) u g z hz
end RibbonColor

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
