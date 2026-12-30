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

public import LeanK6.ColoredSpheres.RibbonOperators.SeamInvariantCut

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 120000

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators.SeamSimple
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open Module Coalgebra HopfAlgebra TensorProduct
open scoped Classical

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

variable (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))

section
variable (V W : Label k J) (g : J) (hg : ∀ x : J, Commute g x)

def onLeft : Module.End k (invSpace (pair V.act W.act)) :=
  onInv _ _ ((V.act g).rTensor W.X)
    (lift_left _ _ W.act (V.act g) fun x y => LinearMap.congr_fun ((hg x).map V.act).eq y)

theorem onLeft_val (z : invSpace (pair V.act W.act)) :
    (onLeft V W g hg z).val = (V.act g).rTensor W.X z.val := rfl

theorem onLeft_pow_val (r : ℕ) (z : invSpace (pair V.act W.act)) :
    (((onLeft V W g hg) ^ r) z).val = (V.act g ^ r).rTensor W.X z.val := by
  rw [← LinearMap.rTensor_pow]
  induction r with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ r ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,onLeft_val,ih]

theorem cut_scalar (i : Fin n) (t : k)
    (h : ∀ y a, decomp e V (V.act g y) i a = t • decomp e V y i a)
    (z : invSpace (pair V.act W.act)) (a : copies e V i) :
    cut e V W (onLeft V W g hg z) i a = t • cut e V W z i a := by
  have hp (x : V.X) : project e V i a (V.act g x) = t • project e V i a x :=
    h x a
  have f (u : V.X ⊗[k] W.X) :
      (project e V i a).rTensor W.X ((V.act g).rTensor W.X u) =
        t • (project e V i a).rTensor W.X u := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,hp,LinearMap.rTensor_tmul,
        TensorProduct.smul_tmul']
  exact Subtype.ext (f z.val)

theorem cut_power_of_scalar (θ : Fin n → kˣ)
    (ht : ∀ i, simple e i g = (θ i : k) • 1)
    (hv : ∀ i z a, cut e V W (onLeft V W g hg z) i a = (θ i : k) • cut e V W z i a)
    {r : ℕ} (hr : ∀ i, simple e i g ^ r = 1) :
    (onLeft V W g hg) ^ r = 1 := by
  apply LinearMap.ext
  intro z
  apply (cut e V W).injective
  funext i a
  have f (p : ℕ) : cut e V W (((onLeft V W g hg) ^ p) z) i a =
      (θ i : k) ^ p • cut e V W z i a := by
    induction p with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ p ih => rw [pow_succ',mul_apply_eq_comp,hv,ih,smul_smul,pow_succ']
  rw [f,one_apply_eq_self]
  have h := hr i
  rw [ht,smul_pow,one_pow] at h
  have q := congrArg (fun m : Module.End k (Fin (d i) → k) =>
    m.rTensor W.X (cut e V W z i a).val) h
  have h1 : (1 : Module.End k (Fin (d i) → k)).rTensor W.X = LinearMap.id :=
    LinearMap.rTensor_id _ _
  rw [LinearMap.rTensor_smul,LinearMap.smul_apply,h1,LinearMap.id_apply] at q
  exact Subtype.ext q

end

include hs in
theorem cut_twists (V W : Label k J) :
    ∃ θ : Fin n → kˣ, ∀ i,
      simple e i T.curl = (θ i : k) • 1 ∧
      simple e i T.twist = (↑((θ i)⁻¹) : k) • 1 ∧
      (∀ z a, cut e V W (onLeft V W T.curl (T.curl_commute hs) z) i a =
        (θ i : k) • cut e V W z i a) ∧
      (∀ z a, cut e V W (onLeft V W T.twist (T.twist_commute hs) z) i a =
        (↑((θ i)⁻¹) : k) • cut e V W z i a) := by
  obtain ⟨θ,hθ⟩ := decomposition e T hs V
  exact ⟨θ,fun i => ⟨(hθ i).1,(hθ i).2.1,
    cut_scalar e V W _ _ i _ (hθ i).2.2.1,cut_scalar e V W _ _ i _ (hθ i).2.2.2⟩⟩

include e hs in
theorem cut_twist_pow {r : ℕ} (h : T.curl ^ r = 1) (V W : Label k J) :
    (onLeft V W T.twist (T.twist_commute hs)) ^ r = 1 := by
  obtain ⟨θ,hθ⟩ := cut_twists e T hs V W
  refine cut_power_of_scalar e V W _ _ (fun i => (θ i)⁻¹) (fun i => (hθ i).2.1)
    (fun i => (hθ i).2.2.2) ?_
  intro i
  have H : simple e i T.curl ^ r = 1 := by rw [← map_pow,h,map_one]
  exact inverse_pow (by rw [← map_mul,T.curl_twist hs,map_one])
    (by rw [← map_mul,T.twist_curl hs,map_one]) H

include e hs in
theorem cut_twist_pow_val {r : ℕ} (h : T.curl ^ r = 1) (V W : Label k J)
    (z : invSpace (pair V.act W.act)) :
    ((V.act T.twist) ^ r).rTensor W.X z.val = z.val := by
  rw [← onLeft_pow_val V W _ (T.twist_commute hs),cut_twist_pow e T hs h,one_apply_eq_self]

end LeanK6.ColoredSpheres.Braid.RibbonOperators.SeamSimple
end
