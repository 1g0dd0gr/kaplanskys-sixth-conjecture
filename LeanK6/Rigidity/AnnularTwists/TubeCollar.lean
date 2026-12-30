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

public import LeanK6.Rigidity.AnnularTwists.TubeSphere

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace Tube

def SmoothShell (A : Collar) : Prop :=
  ∃ (B : Ambient) (f : ℂ → ℂ), Smooth.Diffeo B ∧ ShellEmbedding f ∧
    ∀ z ∈ shell, B (A.point z) = (f z : TwoSphere)

def mid (t : ℝ) : ℂ := (3/2 : ℂ) * (Circle.exp t : ℂ)

theorem mid_norm (t : ℝ) : ‖mid t‖ = 3/2 := by
  rw [mid,norm_mul,Circle.norm_coe,mul_one]
  norm_num

variable {α : Type*} (p : List α)

theorem framed {A : Collar} (ha : A.Avoids (Start p)) {f : Ambient}
    (hd : Smooth.Diffeo f) (hs : A.Supported f) : f ∈ framedHomeos p := by
  refine ⟨hd,1,show AffineAt (Start p) (Start p) f from ?_⟩
  intro i
  have hi : (center (Start p) i : TwoSphere) ∈ A.free :=
    fun k => ha i (image_mono Collar.band_shell k)
  filter_upwards [OnePoint.continuous_coe.continuousAt.tendsto (A.open_free.mem_nhds hi)] with z hz
  rw [germ_refl]
  exact hs _ hz

theorem Curve.exists_twist {γ : ℝ → ℂ} (h : Curve γ) {B : Ambient}
    (hb : Smooth.Diffeo B) (ha : ∀ t i, B.symm (γ t) ≠ (center (Start p) i : TwoSphere))
    (K : Set TwoSphere) (hK : IsClosed K) (hγK : ∀ t, B.symm (γ t) ∉ K) :
    ∃ (A : Collar) (f : framedHomeos p), SmoothShell A ∧ A.Avoids (Start p) ∧
      (∀ t, A.point (mid t) = B.symm (γ t)) ∧ A.Dehn f.val ∧
      ∀ z ∈ shell, A.point z ∉ K := by
  let M := range (fun i => (center (Start p) i : TwoSphere))
  let S := (fun z : ℂ => B.symm z) ⁻¹' (M ∪ K)
  have hc : IsClosed S := ((finite_range _).isClosed.union hK).preimage
    (B.symm.continuous.comp OnePoint.continuous_coe)
  have he : ∀ t, γ t ∉ S := by
    rintro t (⟨i,e⟩ | e)
    · exact ha t i e.symm
    exact hγK t e
  obtain ⟨δ,hd,a⟩ := h.embeddings hc he
  obtain ⟨u,b⟩ := a δ hd le_rfl
  have av : (u.collar B).Avoids (Start p) := by
    rintro i ⟨z,hz,e⟩
    exact b z hz (Or.inl ⟨i,e.symm⟩)
  exact ⟨_,⟨u.twist B,framed p av (u.twist_diffeo hb) (u.supported B)⟩,
    ⟨B,_,hb,u,fun _ _ => B.apply_symm_apply _⟩,av,
    fun t => congrArg (fun z : ℂ => B.symm z) (h.core hd.ne' t),u.dehn B,
    fun z hz he => b z hz (Or.inr he)⟩

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
