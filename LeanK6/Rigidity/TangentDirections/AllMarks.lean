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

public import LeanK6.Rigidity.TangentDirections.LinearExtension
public import LeanK6.Rigidity.TangentDirections.Inclusion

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

namespace Tangent

variable {α : Type*} {p : List α} {u : Fin p.length → LocalFamily}
    {F : PlaneFamily I} {A : Finset (Fin p.length)} {ρ : ℝ}

structure Patches (p : List α) (u : Fin p.length → LocalFamily) (ρ : ℝ)
    (A : Finset (Fin p.length)) (F : PlaneFamily I) : Prop where
  far : ∀ t z, (∀ i, ρ ≤ ‖z-location p i‖) → F.move t z = z
  static : ∀ t, t = 0 ∨ t = 1 → (∀ i, Static (u i) t) → ∀ z, F.move t z = z
  regular : (∀ i, SmoothNear (u i)) → ∀ t, PlaneRegular (F.move t)
  near : ∀ i s, ∀ᶠ q : I × ℂ in 𝓝 (s,0),
    F.move q.1 (location p i + q.2) = location p i + if i ∈ A then u i q.1 q.2 else q.2

theorem Patches.empty (p : List α) (u : Fin p.length → LocalFamily) (ρ : ℝ) :
    Patches p u ρ ∅ constantPlane :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => PlaneRegular.id_regular,
    fun _ _ => Eventually.of_forall fun _ => by simp [constantPlane]⟩

theorem Patches.add_mark (h : Patches p u ρ A F) (hu : ∀ i, Family (u i))
    (hρ : 0 < ρ) {j : Fin p.length} (hj : j ∉ A) :
    ∃ G : PlaneFamily I, Patches p u ρ (insert j A) G := by
  obtain ⟨r,hr,hsep⟩ := Local.separation (ContinuousMap.const Unit (Special.affineSource p))
  obtain ⟨G,kG,sG,rG⟩ := (hu j).extend (location p j) (lt_min hr hρ)
  refine ⟨G.comp F,⟨fun t z hz => ?_,fun t ht he z => ?_,
    fun hs t => (rG (hs j) t).comp (h.regular hs t),fun i s => ?_⟩⟩
  · change G.move t (F.move t z) = _
    rw [h.far t z hz,kG.far t _ ((min_le_right _ _).trans (hz j))]
  · exact (sG t ht (he j) _).trans (h.static t ht he z)
  by_cases e : i = j
  · subst i
    filter_upwards [h.near j s,kG.near s] with q hq kq
    change G.move q.1 (F.move q.1 (location p j + q.2)) = _
    rwa [hq,ite_eq_right hj,ite_eq_left (Finset.mem_insert_self _ _)]
  have hc : Continuous (fun q : I × ℂ => ‖F.move q.1 (location p i + q.2) - location p j‖) :=
    ((F.continuous.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd))).sub continuous_const).norm
  have he : F.move s (location p i + 0) = location p i +
      if i ∈ A then u i s 0 else 0 := (h.near i s).self_of_nhds
  have hs : r < ‖F.move s (location p i + 0) - location p j‖ := by
    rw [he,(hu i).origin,ite_self,add_zero]
    exact lt_of_lt_of_le (show r < 3*r by linarith) (hsep () i j e)
  filter_upwards [h.near i s,(hc.continuousAt (x := (s,0))).eventually (lt_mem_nhds hs)]
    with q hq kq
  change G.move q.1 (F.move q.1 (location p i + q.2)) = _
  rw [kG.far _ _ ((min_le_left _ _).trans (le_of_lt kq)),hq]
  simp [e]

theorem extend_all (hu : ∀ i, Family (u i)) (hρ : 0 < ρ) :
    ∃ F : PlaneFamily I, Patches p u ρ Finset.univ F := by
  have e (A : Finset (Fin p.length)) : ∃ F, Patches p u ρ A F := by
    induction A using Finset.induction_on with
    | empty => exact ⟨_,Patches.empty p u ρ⟩
    | @insert j A hj ih =>
      obtain ⟨F,h⟩ := ih
      exact h.add_mark hu hρ hj
  exact e Finset.univ

theorem Patches.models (h : Patches p u ρ Finset.univ F) (i : Fin p.length) :
    Models (location p i) (location p i) F.sphere (u i) := by
  intro s
  filter_upwards [h.near i s] with q hq
  rw [PlaneFamily.sphere_finite,hq,ite_eq_left (Finset.mem_univ i)]

theorem Patches.track (h : Patches p u ρ Finset.univ F) (hu : ∀ i, Family (u i)) :
    MarkedTrack p 1 F.sphere :=
  ⟨F.continuous_sphere,fun i => ⟨_,hu i,h.models i⟩⟩

theorem Patches.fixed (h : Patches p u ρ Finset.univ F) {t : I} (ht : t = 0 ∨ t = 1)
    (hu : ∀ i, Static (u i) t) : F.sphere t = 1 := by
  apply Homeomorph.ext
  intro z
  cases z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (h.static t ht hu z)

end Tangent

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
