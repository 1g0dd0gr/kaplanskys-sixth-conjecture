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

public import LeanK6.Rigidity.TangentDirections.Correction
public import LeanK6.Rigidity.TangentDirections.Interpolation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

open Tangent

variable {α : Type*} {p : List α} {π : young p.get}

theorem straighten_family {F : I → Ambient} (h : MarkedTrack p π F)
    (ends : ∀ t, t = 0 ∨ t = 1 → AffineAt (Special.affineSource p) (target p π) (F t))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ G : PlaneFamily I,
      (∀ t z, (∀ i, ρ ≤ ‖z-location p i‖) → G.move t z = z) ∧
      (∀ t, t = 0 ∨ t = 1 → G.sphere t = 1) ∧
      MarkedTrack p 1 G.sphere ∧
      Track (Special.affineSource p) (fun _ => target p π)
        (fun t => F t * (G.sphere t)⁻¹) := by
  choose u hu hm using h.vectors
  obtain ⟨G,hG⟩ := extend_all (p := p) hu hρ
  refine ⟨G,hG.far,fun t ht => hG.fixed ht (fun i => ?_),hG.track hu,
    track_iff.mpr ⟨?_,fun i => (hm i).correct (hG.models i) (hu i).origin⟩⟩
  · have k := Track.of_const (S := I) (ends t ht)
    have a := (track_iff (π := π) |>.mp k).2 i
    exact ((hm i).slice (hu i) t).same (a.slice Family.identity 0)
  exact h.joint.comp (continuous_fst.prodMk G.continuous_sphere_symm)

theorem relative_of_tangent {f g : Ambient} (h : tangentRelative p π f g)
    (hf : AffineAt (Special.affineSource p) (target p π) f)
    (hg : AffineAt (Special.affineSource p) (target p π) g) :
    Relative (Special.affineSource p) (target p π) f g := by
  obtain ⟨F,rfl,rfl,k⟩ := h
  have e (t : I) (ht : t = 0 ∨ t = 1) :
      AffineAt (Special.affineSource p) (target p π) (F t) := by
    rcases ht with rfl|rfl
    · exact hf
    exact hg
  obtain ⟨G,_,he,_,hG⟩ := straighten_family k e one_pos
  refine ⟨_,?_,?_,hG⟩
  · rw [he 0 (Or.inl rfl),inv_one,mul_one]
  rw [he 1 (Or.inr rfl),inv_one,mul_one]

theorem tangent_relative_iff {f g : Ambient}
    (hf : AffineAt (Special.affineSource p) (target p π) f)
    (hg : AffineAt (Special.affineSource p) (target p π) g) :
    tangentRelative p π f g ↔ Relative (Special.affineSource p) (target p π) f g :=
  ⟨fun h => relative_of_tangent h hf hg,tangent_of_relative p⟩

theorem straighten_representative {f : Ambient} (hf : Smooth.Diffeo f) (h : Marked p π f)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ G : PlaneFamily I,
      (∀ t z, (∀ i, ρ ≤ ‖z-location p i‖) → G.move t z = z) ∧
      (∀ t, Smooth.Diffeo (G.sphere t)) ∧
      G.sphere 0 = 1 ∧ MarkedTrack p 1 G.sphere ∧
      AffineAt (Special.affineSource p) (target p π) (f * (G.sphere 1)⁻¹) := by
  choose u hu hs he hm using fun i => (h i).path hf.forward
  obtain ⟨G,k⟩ := extend_all (p := p) hu hρ
  refine ⟨G,k.far,fun t => sphere_diffeo G t (k.regular hs t),
    k.fixed (Or.inl rfl) he,k.track hu,?_⟩
  have a : Track (Special.affineSource p) (fun _ : I => target p π)
      (fun _ => f * (G.sphere 1)⁻¹) := by
    refine track_iff.mpr ⟨(f * (G.sphere 1)⁻¹).continuous.comp continuous_snd,fun i => ?_⟩
    exact ((hm i).correct 1 ((k.models i).slice (hu i) 1)).const_models
  exact a.at_time 0

theorem tangent_representative (f : tangentHomeos p) :
    ∃ (g : framedHomeos p) (π : young p.get) (H : I → Ambient),
      H 0 = g.val ∧ H 1 = f.val ∧ MarkedTrack p π H ∧
      (∀ t, Smooth.Diffeo (H t)) := by
  obtain ⟨hf,π,j⟩ := f.property
  have h := (Smooth.framing_iff p hf).mp j
  obtain ⟨G,_,kG,sG,tG,a⟩ := straighten_representative hf h one_pos
  let g : framedHomeos p := ⟨f.val * (G.sphere 1)⁻¹,hf.comp (kG 1).inv,π,a⟩
  refine ⟨g,π,fun t => g.val * G.sphere t,by simp only [sG,mul_one],?_,?_,
    fun t => g.property.1.comp (kG t)⟩
  · exact inv_mul_cancel_right _ _
  have e := (MarkedTrack.constant (affine_marks a) g.property.1).mul tG
  rw [mul_one] at e
  exact e

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
