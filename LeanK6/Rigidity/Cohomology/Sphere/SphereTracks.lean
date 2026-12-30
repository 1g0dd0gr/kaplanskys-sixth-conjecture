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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereChart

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
open scoped Classical unitInterval

namespace FramedMotion

open Topology Filter

abbrev Ambient := TwoSphere ≃ₜ TwoSphere

variable {S : Type*} [TopologicalSpace S]

theorem uniform_germ [CompactSpace S] {P : S → ℂ → Prop} {z : ℂ}
    (h : ∀ s, ∀ᶠ q : S × ℂ in 𝓝 (s,z), P q.1 q.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ s w, ‖w-z‖ ≤ r → P s w := by
  let U := interior {q : S × ℂ | P q.1 q.2}
  have hh : Set.univ ×ˢ {z} ⊆ U := by
    rintro ⟨s,w⟩ ⟨_,hw⟩
    change w = z at hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h s)
  obtain ⟨A,B,_,hB,hA,hz,hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior hh
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hz (Set.mem_singleton z)))
  refine ⟨r/2,half_pos hr,fun s w hw =>
    interior_subset (hAB (show (s,w) ∈ A ×ˢ B from ⟨hA (Set.mem_univ s),k ?_⟩))⟩
  rw [Metric.mem_ball,dist_eq_norm]
  exact hw.trans_lt (half_lt_self hr)

variable {m : ℕ} {x y z : Ordered m} {f g : Ambient}

def AffineAt (x y : Ordered m) (f : Ambient) : Prop :=
  ∀ i, ∀ᶠ w : ℂ in 𝓝 (center x i), f w = (germ x y i w : TwoSphere)

namespace AffineAt

theorem mark (h : AffineAt x y f) (i : Fin m) :
    f (center x i) = (center y i : TwoSphere) :=
  (h i).self_of_nhds.trans (congrArg OnePoint.some (germ_center x y i))

theorem refl (x : Ordered m) : AffineAt x x 1 :=
  fun i => Eventually.of_forall fun w => congrArg OnePoint.some (germ_refl x i w).symm

theorem product (hf : AffineAt y z f) (hg : AffineAt x y g) : AffineAt x z (f*g) := by
  intro i
  have he : Tendsto (germ x y i) (𝓝 (center x i)) (𝓝 (center y i)) := by
    conv_rhs => rw [← germ_center x y i]
    exact (germ_deriv _ _ _ _).continuousAt.tendsto
  filter_upwards [hg i,he.eventually (hf i)] with w h k
  rw [Homeomorph.mul_apply,h,k,germ_comp]

theorem inverse (h : AffineAt x y f) : AffineAt y x f⁻¹ := by
  intro i
  have he : Tendsto (germ y x i) (𝓝 (center y i)) (𝓝 (center x i)) := by
    conv_rhs => rw [← germ_center y x i]
    exact (germ_deriv _ _ _ _).continuousAt.tendsto
  filter_upwards [he.eventually (h i)] with w k
  apply f.symm_apply_eq.mpr
  rw [k,germ_comp,germ_refl]

theorem reindex (h : AffineAt x y f) (π : Perm m) :
    AffineAt (relabel π x) (relabel π y) f := fun i => h (π i)

end AffineAt

structure Track (x : Ordered m) (v : S → Ordered m) (F : S → Ambient) : Prop where
  continuous : Continuous fun q : S × TwoSphere => F q.1 q.2
  near : ∀ i s, ∀ᶠ q : S × ℂ in 𝓝 (s,center x i),
    F q.1 q.2 = (germ x (v q.1) i q.2 : TwoSphere)

namespace Track

variable {v : S → Ordered m} {F : S → Ambient}

theorem uniform [CompactSpace S] (h : Track x v F) (i : Fin m) :
    ∃ r : ℝ, 0 < r ∧ ∀ s w, ‖w-center x i‖ ≤ r →
      F s w = (germ x (v s) i w : TwoSphere) :=
  uniform_germ (h.near i)

theorem at_time (h : Track x v F) (s : S) : AffineAt x (v s) (F s) := by
  intro i
  exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually (h.near i s)

theorem of_const (h : AffineAt x y f) : Track x (fun _ : S => y) (fun _ => f) where
  continuous := f.continuous.comp continuous_snd
  near i s := (continuousAt_snd (p := (s,center x i))).tendsto.eventually (h i)

theorem reindex (h : Track x v F) (π : Perm m) :
    Track (relabel π x) (fun s => relabel π (v s)) F where
  continuous := h.continuous
  near i := h.near (π i)

theorem pull {T : Type*} [TopologicalSpace T] (h : Track x v F) {u : T → S}
    (hu : Continuous u) : Track x (v ∘ u) (F ∘ u) where
  continuous := h.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd)
  near i t := (((hu.comp continuous_fst).prodMk continuous_snd).continuousAt (x := (t,center x i))).tendsto.eventually
    (h.near i (u t))

theorem before (h : Track y v F) (hg : AffineAt x y g) :
    Track x v (fun s => F s * g) := by
  refine ⟨h.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)),?_⟩
  intro i s
  let b (q : S × ℂ) := (q.1,germ x y i q.2)
  have he : Tendsto b (𝓝 (s,center x i)) (𝓝 (s,center y i)) := by
    have hc : ContinuousAt b (s,center x i) :=
      continuousAt_fst.prodMk ((germ_deriv _ _ _ _).continuousAt.comp continuousAt_snd)
    simpa only [b,germ_center] using hc.tendsto
  filter_upwards [continuousAt_snd.tendsto.eventually (hg i),he.eventually (h.near i s)]
    with w h₁ h₂
  change F w.1 (germ x y i w.2) = (germ y (v w.1) i (germ x y i w.2) : TwoSphere) at h₂
  rw [Homeomorph.mul_apply,h₁,h₂,germ_comp]

theorem after (h : Track x (fun _ : S => y) F) (hg : AffineAt y z g) :
    Track x (fun _ => z) (fun s => g * F s) := by
  refine ⟨g.continuous.comp h.continuous,?_⟩
  intro i s
  have he : Tendsto (fun q : S × ℂ => germ x y i q.2) (𝓝 (s,center x i))
      (𝓝 (center y i)) := by
    conv_rhs => rw [← germ_center x y i]
    exact ((germ_deriv _ _ _ _).continuousAt.comp continuousAt_snd).tendsto
  filter_upwards [h.near i s,he.eventually (hg i)] with w h₁ h₂
  rw [Homeomorph.mul_apply,h₁,h₂,germ_comp]

end Track

theorem disk_track (A : DiskIsotopy x y) : Track x A.trail A.sphere := by
  refine ⟨A.continuous_sphere,?_⟩
  obtain ⟨r,hr,h⟩ := A.follows
  intro i t
  filter_upwards [continuousAt_snd.tendsto (Metric.closedBall_mem_nhds _ hr)] with w hw
  exact congrArg OnePoint.some (h w.1 i w.2 (by
    change w.2 ∈ Metric.closedBall _ r at hw
    rwa [Metric.mem_closedBall,dist_eq_norm] at hw))

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
