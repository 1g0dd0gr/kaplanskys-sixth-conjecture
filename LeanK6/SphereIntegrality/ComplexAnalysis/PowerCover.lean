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
public import LeanK6.SphereIntegrality.ComplexAnalysis.RootChart
public import LeanK6.SphereIntegrality.ComplexAnalysis.Unwind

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
open Metric Set Module Complex
open scoped Classical Real
namespace ComplexAnalysis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ}
    {ι : Type} {S : ℂ → Finset V} {g : ι → ℂ → V}

theorem punctured_radius {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z) :
    ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → P z := by
  obtain ⟨r,a,t⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨r,a,fun z d l => t (by rwa [dist_zero_right]) d⟩

theorem power_zero {n : ℕ} (a : 0 < n) :
    Tendsto (fun z : ℂ => z^n) (𝓝 0) (𝓝 0) := by
  simpa [zero_pow a.ne'] using (Hol.id (0 : ℂ)).cont.tendsto.pow n

theorem power_puncture {n : ℕ} (a : 0 < n) :
    Tendsto (fun z : ℂ => z^n) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(power_zero a).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ t => pow_ne_zero _ t⟩

structure PowerCover (S : ℂ → Finset V) (e : ℕ) (ι : Type) (v : ι → ℂ → V) : Prop where
  pos : 0 < e
  hol : ∀ i, Hol (v i) 0
  labels : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Function.Injective (fun i => v i z) ∧
    ∀ w, w ∈ S (z^e) ↔ ∃ i, v i z = w

theorem PowerCover.mem {e : ℕ} (h : PowerCover S e ι g) (i : ι) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), g i z ∈ S (z^e) :=
  h.labels.mono fun _ d => (d.2 _).mpr ⟨i,rfl⟩

theorem power_cover [CompleteSpace V] (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Branches S z)
    (k : ∃ M, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ w ∈ S z, ‖w‖ ≤ M) :
    ∃ (e : ℕ) (ι : Type) (_ : Fintype ι) (v : ι → ℂ → V), PowerCover S e ι v := by
  obtain ⟨r,a,b⟩ := punctured_radius h
  obtain ⟨e,p,I,t,v,l,q⟩ := unwind a b
  obtain ⟨M,d⟩ := k
  have u (i : I) : ∃ g : ℂ → V, Hol g 0 ∧ g =ᶠ[𝓝[≠] 0] v i := by
    refine remove ((ann.near p a).mono fun _ m => q i _ m) ⟨M,?_⟩
    filter_upwards [ann.near p a,(power_puncture p).eventually d] with z y j using j _ (l.has i y)
  choose g x y using u
  refine ⟨e,I,t,g,p,x,?_⟩
  filter_upwards [ann.near p a,eventually_all.mpr y] with z w j
  simp only [show (fun i => g i z) = (fun i => v i z) from funext j]
  exact ⟨l.inj _ w,by simpa only [j] using l.mem _ w⟩

variable {f : ℂ × ℂ → ℂ} {R : ℝ}

theorem Tube.off_branches (h : Tube f 0 0 R) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Branches (fun y => zeros (fiber f y) 0 R) z := by
  obtain ⟨d,b⟩ := h.decided_card.punctured
  rw [eventually_nhdsWithin_iff] at b ⊢
  filter_upwards [h.near,b.eventually_nhds] with z k l n
  apply k.branches
  filter_upwards [l,eventually_ne_nhds n] with w q r
  exact (q r).trans (l.self_of_nhds n).symm

theorem Tube.power (h : Tube f 0 0 R) (a : ∀ w ∈ closedBall (0 : ℂ) R, f (0,w) = 0 → w = 0) :
    ∃ (e : ℕ) (I : Type) (_ : Fintype I) (v : I → ℂ → ℂ),
      PowerCover (fun y => zeros (fiber f y) 0 R) e I v ∧ ∀ i, v i 0 = 0 := by
  have n : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ w ∈ zeros (fiber f z) 0 R, ‖w‖ ≤ R := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.near] with z m w t
    simpa [mem_closedBall] using (m.disc.mem.mp t).1
  obtain ⟨e,I,t,v,l⟩ := power_cover h.off_branches ⟨R,n⟩
  refine ⟨e,I,t,v,l,fun i => tendsto_nhds_unique
    ((l.hol i).cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_⟩
  intro U m
  change ∀ᶠ y in 𝓝[≠] (0 : ℂ), v i y ∈ U
  filter_upwards [l.mem i,(power_zero l.pos).eventually (h.confined a m) |>.filter_mono
    nhdsWithin_le_nhds] with z p u using u _ p

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
