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

public import LeanK6.SphereIntegrality.IntegralModels.Develop

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Set

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

variable {M X : Type*} [Group M] [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem Estimate.gap_inv (E : Estimate X M) {x y : X} {A B : M} {l u k : ℝ}
    (ha : E.bd x y l A) (hb : E.bd x y u B) (h : E.gap x y k A B) :
    E.gap y x (l+k+u) A⁻¹ B⁻¹ := by
  have e := E.right (E.left (E.inv ha) (E.symm h)) (E.inv hb)
  rwa [mul_inv_cancel_right,inv_mul_cancel,one_mul] at e

namespace Germ
variable {E : Estimate X M} {k : ℝ} {F : Germ E k} {γ σ : ℝ → X}
    {a b l r s t L U : ℝ} {f g : ℝ → M}

def patch (F : Germ E k) (x : X) := interior {y | E.bd x y 1 (F.F x y) ∧
    ∀ᶠ z in 𝓝 y, E.gap x z k (F.F x y * F.F y z) (F.F x z)}

theorem patch_open (F : Germ E k) (x : X) : IsOpen (F.patch x) := isOpen_interior

theorem patch_nhds (F : Germ E k) (x : X) : F.patch x ∈ 𝓝 x :=
  interior_mem_nhds.mpr ((F.small x).and (F.law x))

theorem patch_bd {x y : X} (h : y ∈ F.patch x) : E.bd x y 1 (F.F x y) :=
  (interior_subset h).1

theorem patch_gap {x y : X} (h : y ∈ F.patch x) :
    ∀ᶠ z in 𝓝 y, E.gap x z k (F.F x y * F.F y z) (F.F x z) :=
  (interior_subset h).2

def based (F : Germ E k) (x : X) (γ : ℝ → X) (f : ℝ → M) (t : ℝ) :=
  f t * (F.F x (γ t))⁻¹

theorem Along.based_bd (h : F.Along γ a b L f) {x : X} (ht : t ∈ Icc a b)
    (p : γ t ∈ F.patch x) : E.bd (γ a) x (L+1) (F.based x γ f t) :=
  E.mul (h.bd t ht) (E.inv (patch_bd p))

theorem Along.in_patch (h : F.Along γ a b L f) (cont : ContinuousOn γ (Icc a b))
    {x : X} (sub : Icc l r ⊆ Icc a b) (p : ∀ u ∈ Icc l r, γ u ∈ F.patch x)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    E.gap (γ a) x (k+L+2) (F.based x γ f s) (F.based x γ f t) := by
  refine Estimate.locally (u := F.based x γ f) ?_ hs ht
  intro u hu
  have d := h.near u (sub hu)
  have c := ((cont.mono sub) u hu).eventually (patch_gap (p u hu))
  filter_upwards [c,d.filter_mono (nhdsWithin_mono u sub),self_mem_nhdsWithin] with v hv e hv'
  have eq := E.left (h.based_bd (sub hu) (p u hu)) (E.symm hv)
  simp only [based,← mul_assoc,inv_mul_cancel_right] at eq
  have z := E.trans eq (E.relax e (by linarith))
  have w := E.right z (E.inv (patch_bd (p v hv')))
  rw [mul_inv_cancel_right] at w
  exact E.relax w (by linarith)

def delta (F : Germ E k) (γ σ : ℝ → X) (f g : ℝ → M) (t : ℝ) :=
  f t * F.F (γ t) (σ t) * (g t)⁻¹

theorem compare_patch (h : F.Along γ a b L f) (h' : F.Along σ a b L g)
    (cont : ContinuousOn γ (Icc a b)) (cont' : ContinuousOn σ (Icc a b))
    (sub : Icc l r ⊆ Icc a b) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (p : ∀ u ∈ Icc l r, γ u ∈ F.patch (γ s)) (q : ∀ u ∈ Icc l r, σ u ∈ F.patch (γ s))
    (e : E.gap (γ s) (σ t) k (F.F (γ s) (γ t) * F.F (γ t) (σ t)) (F.F (γ s) (σ t)))
    (hl : 0 ≤ L) :
    E.gap (γ a) (σ a) (k+4*L+5) (F.delta γ σ f g s) (F.delta γ σ f g t) := by
  have fg := h.in_patch cont sub p hs ht
  have gg := h'.in_patch cont' sub q hs ht
  have bs := h.based_bd (sub hs) (p s hs)
  have bt := h.based_bd (sub ht) (p t ht)
  have cs := h'.based_bd (sub hs) (q s hs)
  have ct := h'.based_bd (sub ht) (q t ht)
  have m := E.left bs (E.gap_inv cs ct gg)
  have n := E.right fg (E.inv ct)
  have z := E.trans (E.relax m (b := k+4*L+5) (by linarith)) (E.relax n (by linarith))
  have f₀ := E.right (E.left bt (E.symm e)) (E.inv (h'.bd t (sub ht)))
  simp only [based,F.self,inv_one,mul_one,mul_inv_rev,inv_inv,← mul_assoc,
    inv_mul_cancel_right] at z f₀
  exact E.trans z (E.relax f₀ (by linarith))

end Germ
end SphereIntegrality
end
