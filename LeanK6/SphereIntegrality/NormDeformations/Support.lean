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
public import LeanK6.SphereIntegrality.NormDeformations.Plane

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Metric
variable {E W ι : Type} [NormedAddCommGroup E] [Zero W]
    {P R C θ : ℝ} {z : E} {N : E → ℂ → W → ℝ} {v q : ℂ}
    {A : Set ℂ} {f : ι → E → ℂ} {d : ι → ℝ}

def Supports (M : ℂ → W → ℝ) (v : ℂ) (A : Set ℂ) (q : ℂ) (u : W) : Prop :=
  ∀ p ∈ A, Real.log (M v u) + ⟪p-v,q⟫ ≤ Real.log (M p u)

structure Upper (N : E → ℂ → W → ℝ) (z : E) (v : ℂ) (f : ι → E → ℂ)
    (d : ι → ℝ) : Prop where
  cont : ∀ i, ContinuousAt (f i) z
  compare : ∀ ε > 0, ∃ A ∈ 𝓝 v, ∀ᶠ w in 𝓝 z, ∀ u, u ≠ 0 → ∃ i,
    |Real.log (N w v u) - Real.log (N z v u)| ≤ (d i + ε) * dist w z ∧
    (Supports (N w) v A (f i w) u ∨ Supports (N z) v A (f i z) u)

def Fitted (N : E → ℂ → W → ℝ) (z : E) (P R B θ : ℝ) : Prop :=
  ∀ v, ‖v‖ ≤ R → ∃ (ι : Type) (_ : Finite ι) (f : ι → E → ℂ) (d : ι → ℝ),
    Upper N z v f d ∧
    (v = 0 → ∀ i, d i ≤ B) ∧
    (∀ r, v = focus P r → ∀ i, f i z = phase P r → d i ≤ θ * B)

theorem Upper.small [Finite ι] (b : Upper N z v f d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ u, u ≠ 0 → |Real.log (N w v u) - Real.log (N z v u)| ≤ ε := by
  obtain ⟨_,_,k⟩ := b.compare 1 one_pos
  have t (i : ι) : ∀ᶠ w in 𝓝 z, (d i + 1)*dist w z < ε := by
    have c : Continuous (fun w => (d i+1)*dist w z) := by fun_prop
    exact (c.tendsto z).eventually (gt_mem_nhds (by simpa using he))
  filter_upwards [k,eventually_all.mpr t] with w h e u hu
  obtain ⟨i,hi,_⟩ := h u hu
  exact hi.trans (e i).le

theorem Fitted.small (h : Fitted N z P R C θ) (hv : ‖v‖ ≤ R) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ u, u ≠ 0 → |Real.log (N w v u) - Real.log (N z v u)| ≤ ε := by
  obtain ⟨_,_,_,_,k,_⟩ := h v hv
  exact k.small ε he

theorem separates (hv : ‖v‖ < R) (a : A ∈ 𝓝 v) {q' : ℂ} (ne : q' ≠ q) :
    ∃ p ∈ A, ‖p‖ < R ∧ 0 < ⟪p-v,q'-q⟫ := by
  have h : Tendsto (fun r : ℝ => v+r • (q'-q)) (𝓝[>] 0) (𝓝 v) := by
    have c : Continuous (fun r : ℝ => v+r • (q'-q)) := by fun_prop
    simpa only [zero_smul,add_zero] using (c.continuousWithinAt (s := Set.Ioi 0)
      (x := 0)).tendsto
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,j,k⟩ := (pos.and
    ((h.eventually a).and ((h.norm).eventually (gt_mem_nhds hv)))).exists
  refine ⟨_,j,k,?_⟩
  rw [add_sub_cancel_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))

theorem Fitted.select (h : Fitted N z P R C θ) (hv : ‖v‖ < R) (a : A ∈ 𝓝 v)
    {g s : E → ℂ} (cg : ContinuousAt g z) (cs : Tendsto s (𝓝 z) (𝓝 q)) :
    ∀ᶠ w in 𝓝 z, ∀ u, u ≠ 0 → (Straight (N w) R (s w) u ∨ Straight (N z) R (s w) u) →
      (Supports (N w) v A (g w) u ∨ Supports (N z) v A (g z) u) → g z = q := by
  by_cases eq : g z = q
  · exact .of_forall fun _ _ _ _ _ => eq
  obtain ⟨p,hp,k,lt⟩ := separates hv a eq
  let ε := ⟪p-v,g z-q⟫/4
  have he : 0 < ε := div_pos lt (by norm_num)
  have far : 2*ε < ⟪p-v,g z-q⟫ := by unfold ε; linarith
  have sep (b : E → ℂ) (t : Tendsto b (𝓝 z) (𝓝 (g z))) :
      ∀ᶠ w in 𝓝 z, 2*ε < ⟪p-v,b w-s w⟫ := by
    have t' : Tendsto (fun w => ⟪p-v,b w-s w⟫) (𝓝 z) (𝓝 ⟪p-v,g z-q⟫) :=
      tendsto_const_nhds.inner (t.sub cs)
    exact t'.eventually (lt_mem_nhds far)
  filter_upwards [sep g cg.tendsto,sep (fun _ => g z) tendsto_const_nhds,h.small hv.le ε he,
    h.small k.le ε he] with w hw hz sv sp u hu line l
  have bv := abs_le.mp (sv u hu)
  have bp := abs_le.mp (sp u hu)
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at hw hz
  rcases line with line|line <;> have x := line v hv.le <;> have y := line p k.le <;>
    rcases l with l|l <;> have b := l p hp <;> rw [inner_sub_left] at b <;> exfalso <;> linarith


theorem Fitted.variation (h : Fitted N z P R C θ) (hr : 0 ≤ R) (t : 0 < θ)
    (wide : ∀ r, ‖focus P r‖ < R) : Variation N z P R (C+1) θ := by
  refine ⟨?_,fun _ hv => h.small hv,?_⟩
  · obtain ⟨_,_,_,_,b,zero,_⟩ := h 0 (by simpa)
    obtain ⟨_,_,k⟩ := b.compare 1 one_pos
    filter_upwards [k] with w hw u hu
    obtain ⟨i,e,_⟩ := hw u hu
    exact e.trans (mul_le_mul_of_nonneg_right (by linarith [zero rfl i]) dist_nonneg)
  · intro r s hs
    obtain ⟨ι,_,f,d,b,_,tuned⟩ := h _ (wide r).le
    obtain ⟨A,ha,law⟩ := b.compare θ t
    have ev := eventually_all.mpr fun i => h.select (wide r) ha (b.cont i) hs
    filter_upwards [law,ev] with w hw choose u hu hu'
    obtain ⟨i,e,a⟩ := hw u hu
    have hi := tuned r rfl i (choose i u hu hu' a)
    rw [← mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end Tilt
end SphereIntegrality
end
