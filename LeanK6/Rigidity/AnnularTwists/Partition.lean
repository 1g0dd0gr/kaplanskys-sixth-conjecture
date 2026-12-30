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

public import LeanK6.Rigidity.AnnularTwists.Realization

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

namespace Tube

def disc : Set TwoSphere := OnePoint.some '' ball (0:ℂ) (3/2)

theorem in_disc (z : ℂ) : (z : TwoSphere) ∈ disc ↔ ‖z‖ < 3/2 := by
  rw [disc,OnePoint.coe_injective.mem_set_image,mem_ball_zero_iff]

theorem apart : Disjoint disc (exterior (3/2)) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ k
  exact (mem_ball_zero_iff.mp hz).asymm ((exterior_finite _ _).mp k)

theorem mid_iff (z : ℂ) : ‖z‖ = 3/2 ↔ ∃ t, mid t = z := by
  refine ⟨fun h => ?_,?_⟩
  · have a : z ≠ 0 := fun e => by rw [e,norm_zero] at h; norm_num at h
    obtain ⟨t,e⟩ := Circle.exp_surjective (SNC.direction z a)
    refine ⟨t,?_⟩
    have k := SNC.direction_reconstruct z a
    rw [h,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat,← e] at k
    exact k
  rintro ⟨t,rfl⟩
  exact mid_norm t

variable {B : Ambient} {A : Collar}
    (e : ∀ t, A.point (mid t) = B.symm (mid t))

include e

theorem off_mid {q : TwoSphere} (hq : q ∈ A.free) :
    B q ∈ disc ∪ exterior (3/2) := by
  generalize a : B q = z
  cases z using OnePoint.rec with
  | infty => exact .inr (exterior_infty _)
  | coe z =>
    rcases lt_trichotomy ‖z‖ (3/2) with h|h|h
    · exact .inl ((in_disc z).mpr h)
    · obtain ⟨t,rfl⟩ := (mid_iff z).mp h
      exact False.elim (hq ⟨_,mid_band t,(e t).trans (B.symm_apply_eq.mpr a.symm)⟩)
    exact .inr ((exterior_finite _ _).mpr h)

theorem mem_side {p q : TwoSphere} (hp : p ∈ A.free)
    (hq : q ∈ connectedComponentIn A.free p) :
    B p ∈ disc ↔ B q ∈ disc := by
  let S := B '' connectedComponentIn A.free p
  have s : IsPreconnected S :=
    isPreconnected_connectedComponentIn.image _ B.continuous.continuousOn
  have k : S ⊆ disc ∪ exterior (3/2) := image_subset_iff.mpr
    fun _ h => off_mid e (connectedComponentIn_subset _ _ h)
  have d : IsOpen disc := OnePoint.isOpenMap_coe _ isOpen_ball
  have a : B p ∈ S := mem_image_of_mem _ (mem_connectedComponentIn hp)
  have b : B q ∈ S := mem_image_of_mem _ hq
  exact ⟨fun h => s.subset_left_of_subset_union d (exterior_open _) apart k ⟨_,a,h⟩ b,
    fun h => s.subset_left_of_subset_union d (exterior_open _) apart k ⟨_,b,h⟩ a⟩

omit e


def poles (B : Ambient) : Set TwoSphere := {B.symm (0:ℂ),B.symm ∞}

theorem mid_avoids (B : Ambient) (t : ℝ) : B.symm (mid t) ∉ poles B := by
  rintro (a|a)
  · have h := mid_norm t
    rw [OnePoint.coe_injective (B.symm.injective a),norm_zero] at h
    norm_num at h
  exact OnePoint.coe_ne_infty _ (B.symm.injective a)

variable (hd : ∀ z ∈ shell, A.point z ∉ poles B)

include e hd

theorem split_poles : B A.left ∈ disc ↔ B A.right ∉ disc := by
  have h (q : TwoSphere) (hq : q ∈ poles B) :
      (B q ∈ disc ↔ B A.left ∈ disc) ∨ (B q ∈ disc ↔ B A.right ∈ disc) := by
    have ho : q ∉ A.point '' shell := by rintro ⟨w,hw,rfl⟩; exact hd w hw hq
    have hf : q ∈ A.free := fun s => ho (image_mono Collar.band_shell s)
    exact (A.two_sides ho).imp (mem_side e hf) (mem_side e hf)
  have a := h (B.symm (0:ℂ)) (by simp [poles])
  have b := h (B.symm ∞) (by simp [poles])
  have n : (∞ : TwoSphere) ∉ disc := disjoint_right.mp apart (exterior_infty _)
  have t : ((0:ℂ) : TwoSphere) ∈ disc := (in_disc 0).mpr (by norm_num)
  rw [B.apply_symm_apply] at a b
  tauto

theorem identify {m : ℕ} {x : Ordered m} (hx : A.Avoids x) {R S : Finset (Fin m)}
    (s : Situated A x R) (hs : ∀ i, i ∈ S ↔ B (center x i) ∈ disc) :
    R = S ∨ R = Sᶜ := by
  have f (i : Fin m) : (center x i : TwoSphere) ∈ A.free :=
    fun k => hx i (image_mono Collar.band_shell k)
  have a (i : Fin m) (hi : i ∈ R) : i ∈ S ↔ B A.left ∈ disc :=
    (hs i).trans (mem_side e (f i) ((s i).1 hi))
  have b (i : Fin m) (hi : i ∉ R) : i ∈ S ↔ B A.right ∈ disc :=
    (hs i).trans (mem_side e (f i) ((s i).2 hi))
  have k := split_poles e hd
  by_cases h : B A.left ∈ disc
  · left
    exact Finset.ext fun i => ⟨fun hi => (a _ hi).mpr h,fun hi => by
      by_contra u
      exact k.mp h ((b _ u).mp hi)⟩
  right
  have j : B A.right ∈ disc := of_not_not (mt k.mpr h)
  refine Finset.ext fun i => ?_
  rw [Finset.mem_compl]
  exact ⟨fun hi => mt (a _ hi).mp h,fun hi => by
    by_contra u
    exact hi ((b _ u).mpr j)⟩

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
