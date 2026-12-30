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

public import LeanK6.LinkInvariants.AngularCoordinates.Neighbors

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Angular
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg Radial SweepRead Spatial
open scoped Classical ContDiff
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {A B : Leg m}
    {f h : Component g → ℝ → E3} {c : Component g}

variable [NeZero n] {v : Component g → Fin n → E3} {p : Vertex (Component g) n}

theorem after (h : Polygon v) (u : ∃ z, clock g A s = grid n z) (c : shape v A s = node v p)
    {L : Filter ℝ} (t : L ≤ 𝓝 s) (pos : ∀ᶠ r in L, clock g A s < clock g A r) :
    ∀ᶠ r in L, Towards v p (cycle _ n p) (shape v A r) := by
  obtain ⟨z,e⟩ := u
  have f := vertex_unique h (c.symm.trans (shape_node v A e))
  subst p
  have m : Tendsto (clock g A) L (𝓝[>] (grid n z)) := by
    rw [← e]
    exact tendsto_nhdsWithin_iff.mpr ⟨((clock_cont g A).tendsto s).mono_left t,pos⟩
  exact m.eventually (outgoing v _ z)

theorem prior (h : Polygon v) (u : ∃ z, clock g A s = grid n z) (c : shape v A s = node v p)
    {L : Filter ℝ} (t : L ≤ 𝓝 s) (pos : ∀ᶠ r in L, clock g A r < clock g A s) :
    ∀ᶠ r in L, Towards v p ((cycle _ n).symm p) (shape v A r) := by
  obtain ⟨z,e⟩ := u
  have f := vertex_unique h (c.symm.trans (shape_node v A e))
  subst p
  have m : Tendsto (clock g A) L (𝓝[<] (grid n z)) := by
    rw [← e]
    exact tendsto_nhdsWithin_iff.mpr ⟨((clock_cont g A).tendsto s).mono_left t,pos⟩
  exact m.eventually (incoming v _ z)

theorem valley (h : Polygon v) (a : Aligned g n) {Y : Event m → ℝ}
    (j : Profile (shape v) b es Y) (e : low (shape v) i = node v p) : Valley v p := by
  have y : ∀ᶠ s in 𝓝[>] (-(1/4) : ℝ), -(1/4) < s := self_mem_nhdsWithin
  have er := (j.joined.lower i).trans e
  have m := after h (aligned_bottom a _) er nhdsWithin_le_nhds
    (y.mono (fun _ hr => rise_clock g i hr))
  have l := prior h (aligned_bottom a (fall i)) e nhdsWithin_le_nhds
    (y.mono (fun _ hr => fall_clock g i hr))
  have z : ∀ᶠ s in 𝓝[>] (-(1/4) : ℝ), s < 1/4 :=
    (gt_mem_nhds (show (-(1/4) : ℝ) < 1/4 by norm_num) : ∀ᶠ s in 𝓝 (-(1/4) : ℝ), s < 1/4).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s,hr,hl,hs,hz,q₁,q₂⟩ := (m.and (l.and (y.and (z.and (j.birth i))))).exists
  have u (A : Leg _) := j.rising.mono A left_end ⟨hs.le,hz.le⟩ hs
  have r := u (rise i)
  have w := u (fall i)
  change low (shape v) i 1 < _ at w
  dsimp only at r
  rw [er] at r
  rw [e] at q₁ q₂ w
  exact ⟨hl.lt w,hr.lt r,hl.gt q₁,hr.lt q₂⟩

theorem peak (h : Polygon v) (a : Aligned g n) {Y : Event m → ℝ}
    (j : Profile (shape v) b es Y) (e : high (shape v) i = node v p) : Peak v p := by
  have y : ∀ᶠ s in 𝓝[<] (1/4 : ℝ), s < 1/4 := self_mem_nhdsWithin
  have er : shape v (rise (g.symm i)) (1/4) = node v p := by
    rw [j.joined.upper,Equiv.apply_symm_apply,e]
  have l := prior h (aligned_top a _) er nhdsWithin_le_nhds
    (y.mono (fun _ hr => rise_clock g _ hr))
  have m := after h (aligned_top a (fall i)) e nhdsWithin_le_nhds
    (y.mono (fun _ hr => fall_clock g i hr))
  have z : ∀ᶠ s in 𝓝[<] (1/4 : ℝ), -(1/4) < s :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨s,hr,hl,hs,hz⟩ := (m.and (l.and (y.and z))).exists
  have u (A : Leg _) := j.rising.mono A ⟨hz.le,hs.le⟩ right_end hs
  have r := u (rise (g.symm i))
  have w := u (fall i)
  change _ < high (shape v) i 1 at w
  dsimp only at r
  rw [er] at r
  rw [e] at w
  exact ⟨hl.gt r,hr.gt w⟩


theorem anchors (h : Polygon v) (a : Aligned g n) {Y : Event m → ℝ}
    (j : Profile (shape v) b es Y) {c : Component g → D} {κ : Fin m → D}
    (e : ∀ i, c (component g i) = κ i) : Anchors (shape v) v c κ := by
  refine ⟨fitted b a h,fun i => ?_,fun i => ?_⟩
  · obtain ⟨_,q⟩ := aligned_bottom a (rise i)
    have r := (j.joined.lower i).symm.trans (shape_node v _ q)
    exact ⟨_,r,valley h a j r,e _⟩
  obtain ⟨_,q⟩ := aligned_top a (fall i)
  have r : high (shape v) i = _ := shape_node v _ q
  exact ⟨_,r,peak h a j r⟩

end LeanK6.Divisibility.Angular
end

