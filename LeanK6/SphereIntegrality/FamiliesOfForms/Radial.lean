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
public import LeanK6.SphereIntegrality.FamiliesOfForms.PrimitiveContinuation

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : Data A} {q : F → E} {s t u : F} {V : Set F}

namespace Data
variable {H J : FieldValues F E} {B : D.Frame q}

def Tight (A : FormFamily E) (q : F → E) (M : ℝ) (y : F) :=
  ∀ w ∈ A.support (q y), ‖w.comp (fderiv ℂ q y)‖ ≤ M

variable {M : ℝ}

theorem Frame.lim (B : D.Frame q) (h : (𝓝[B.U] (0:F)).NeBot)
    (a : 0 < M) (k : ∀ y ∈ B.U, Tight A q M y) (i : B.ι) :
    ∃ b : ℂ, Tendsto (B.f i) (𝓝[B.U] (0:F)) (𝓝 b) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε p => ?_⟩
  let δ := ε / 2 / M
  have t : 0 < δ := by unfold δ; positivity
  refine ⟨B.f i '' (ball 0 δ ∩ B.U),image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:F) t)) self_mem_nhdsWithin),?_⟩
  rintro _ ⟨x,⟨u,m⟩,rfl⟩ _ ⟨y,⟨v,n⟩,rfl⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Frame.bound n m (fun _ b => k _ (B.cv.segment_subset n m b)) i)
  rw [← dist_eq_norm,mul_comm,← lt_div_iff₀ a]
  have e := (dist_triangle_right x y 0).trans_lt (add_lt_add (mem_ball.mp u) (mem_ball.mp v))
  rwa [show ε/M = δ+δ by unfold δ; ring]

theorem radial_mem (o : IsOpen V) (k : Convex ℝ V) (c : (0:F) ∈ closure V) (h : t ∈ V) :
    Tendsto (fun r : ℝ => r • t) (𝓝[>] 0) (𝓝[V] (0:F)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa only [zero_smul] using
      ((show Continuous (fun r : ℝ => r • t) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
    with r b j
  have u := k.openSegment_interior_closure_subset_interior (o.interior_eq.symm ▸ h) c
    (show r • t ∈ openSegment ℝ t (0:F) from
      ⟨r,1-r,b,sub_pos.mpr j,add_sub_cancel _ _,by rw [smul_zero,add_zero]⟩)
  exact interior_subset u

def radial (D : Data A) (q : F → E) : FieldValues F E :=
  fun t w => limUnder (𝓝[>] (0:ℝ)) (fun r => D.carry q 0 (r • t) t w)

variable [FiniteDimensional ℂ E]

theorem Frame.radial_value (c : (0:F) ∈ closure B.U) (m : t ∈ B.U)
    {i : B.ι} {b : ℂ} (l : Tendsto (B.f i) (𝓝[B.U] (0:F)) (𝓝 b)) :
    D.radial q t (B.w i t) = B.f i t - b := by
  have u := radial_mem B.op B.cv c m
  apply Tendsto.limUnder_eq
  refine (tendsto_const_nhds.sub (l.comp u)).congr' ?_
  filter_upwards [u.eventually self_mem_nhdsWithin] with r p
  change B.f i t - B.f i (r • t) = D.carry q 0 (r • t) t (B.w i t)
  change r • t ∈ B.U at p
  rw [Frame.carry p m]
  exact (zero_add _).symm

theorem Frame.radial_at (c : (0:F) ∈ closure B.U) (m : t ∈ B.U)
    (a : 0 < M) (k : ∀ y ∈ B.U, Tight A q M y) :
    PotentialAt A q (D.radial q) t ∧ ∀ w ∈ A.support (q t), ‖D.radial q t w‖ ≤ M * ‖t‖ := by
  have d := mem_closure_iff_nhdsWithin_neBot.mp c
  constructor
  · refine Frame.potential m fun i => ?_
    obtain ⟨b,l⟩ := B.lim d a k i
    filter_upwards [B.op.eventually_mem m] with y h
    rw [Frame.radial_value c h l,Frame.radial_value c m l]
    abel
  intro w u
  obtain ⟨i,rfl⟩ := Frame.index m u
  obtain ⟨b,l⟩ := B.lim d a k i
  rw [Frame.radial_value c m l]
  have n : Tendsto (fun y => t-y) (𝓝[B.U] (0:F)) (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
      (show Tendsto (fun y => y) (𝓝[B.U] (0:F)) (𝓝 0) from nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub l).norm) (tendsto_const_nhds.mul n.norm)
  filter_upwards [self_mem_nhdsWithin] with y h
  exact Frame.bound h m (fun _ v => k _ (B.cv.segment_subset h m v)) i

variable [FiniteDimensional ℂ F]

theorem radial_near (a : 0 < M)
    (k : ∀ᶠ t in 𝓝[≠] (0:F), t ∈ D.locus q ∧ Tight A q M t) :
    ∀ᶠ t in 𝓝[≠] (0:F), PotentialAt A q (D.radial q) t ∧
      ∀ w ∈ A.support (q t), ‖D.radial q t w‖ ≤ M * ‖t‖ := by
  obtain ⟨R,p,d⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp k)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 (half_pos p))]
    with t n h
  have t₀ : 0 < ‖t‖ := norm_pos_iff.mpr n
  have j (y : F) (b : y ∈ ball t ‖t‖) : y ∈ D.locus q ∧ Tight A q M y := by
    apply d
    · rw [mem_ball]
      rw [mem_ball,dist_zero_right] at h
      exact (dist_triangle y t 0).trans_lt (by rw [dist_zero_right]; linarith [mem_ball.mp b])
    rintro (e : y = 0)
    simp [e] at b
  obtain ⟨C,l⟩ := frame_of_convex isOpen_ball (convex_ball _ _) (fun _ b => (j _ b).1)
    (mem_ball_self t₀)
  exact Frame.radial_at (B := C) (by rw [l,closure_ball _ t₀.ne']; simp) (by rw [l]; exact mem_ball_self t₀)
    a (fun y h => (j y (l ▸ h)).2)

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
