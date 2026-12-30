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
public import LeanK6.SphereIntegrality.LocalDecompositions.Sector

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
open Set Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inward_small (v t : ℂ) (e : ⟪v,t⟫ < 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖v + h • t‖ < ‖v‖ := by
  have cg : Continuous (fun h : ℝ => h * ‖t‖ ^ 2) := by fun_prop
  have a : ∀ᶠ h : ℝ in 𝓝 (0:ℝ), h * ‖t‖ ^ 2 < -2 * ⟪v,t⟫ :=
    (cg.tendsto 0).eventually (gt_mem_nhds (by change 0 * ‖t‖^2 < -2 * ⟪v,t⟫; linarith))
  have b : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [b,a.filter_mono nhdsWithin_le_nhds] with h p f
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg p.le]
  linarith only [mul_lt_mul_of_pos_left f p]

def Within (v t : ℂ) : Prop := ‖t‖ < ‖v‖ ∨ v = 0 ∧ t = 0

theorem tilt_inward (v t : ℂ) (e : ⟪v,t⟫ = 0) (z : v = 0 → t = 0) {c : ℝ} (p : 0 < c) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Within v (v + h • (t - c • v)) := by
  by_cases hv : v = 0
  · exact .of_forall fun h => .inr ⟨hv,by simp [z hv,hv]⟩
  refine (inward_small v _ ?_).mono fun _ r => Or.inl r
  rw [inner_sub_right,e,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact sub_neg.mpr (mul_pos p (pow_pos (norm_pos_iff.mpr hv) _))

theorem two_ends {z e : E × ℂ} {U V : Set (E × ℂ)} (hu : U ∈ 𝓝 z) (hv : V ∈ 𝓝 e)
    (t : ⟪z.2,e.2⟫ = 0) (k : z.2 = 0 → e.2 = 0) :
    ∃ a ∈ U, ∃ b ∈ U, Within z.2 a.2 ∧ Within z.2 b.2 ∧ Aims V a z ∧ Aims V z b := by
  have p : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have m (f : ℝ → E × ℂ) (c : Continuous f) (g : f 0 = e) : ∀ᶠ h in 𝓝[>] 0, f h ∈ V :=
    ((c.tendsto 0).eventually (by rwa [g] : V ∈ 𝓝 (f 0))).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,r,l,y⟩ := (p.and ((m (fun h => e + h • z) (by fun_prop) (by simp)).and
    (m (fun h => e - h • z) (by fun_prop) (by simp)))).exists
  have q (d : E × ℂ) : ∀ᶠ h in 𝓝[>] (0:ℝ), z + h • d ∈ U := by
    have a : Continuous (fun h : ℝ => z + h • d) := by fun_prop
    exact ((a.tendsto 0).eventually (by simpa using hu : U ∈ 𝓝 (z + (0:ℝ) • d))).filter_mono
      nhdsWithin_le_nhds
  have b := tilt_inward z.2 e.2 t k r
  have a := tilt_inward z.2 (-e.2) (by rw [inner_neg_right,t,neg_zero]) (fun h => by rw [k h,neg_zero]) r
  obtain ⟨h,hp,ma,mb,u,w⟩ := (p.and ((q (-e - c • z)).and ((q (e - c • z)).and (a.and b)))).exists
  refine ⟨_,ma,_,mb,u,w,⟨h,hp,_,l,?_⟩,⟨h,hp,_,y,?_⟩⟩
  · rw [← neg_add',smul_neg,← sub_eq_add_neg,sub_sub_cancel]
  · exact add_sub_cancel_left _ _

theorem within_close {z : E × ℂ} {U : Set (E × ℂ)} (hu : U ∈ 𝓝 z) (ne : z.2 ≠ 0) :
    z ∈ closure (U ∩ {p | ‖p.2‖ < ‖z.2‖}) := by
  apply mem_closure_iff_nhds.mpr
  intro S hs
  obtain ⟨a,⟨x,y⟩,_,_,w,_⟩ := two_ends (inter_mem hs hu) (univ_mem : Set.univ ∈ 𝓝 (0 : E × ℂ))
    (by simp) (by simp)
  exact ⟨a,x,y,w.resolve_right (fun h => ne h.1)⟩

end Tilt
end SphereIntegrality
end
