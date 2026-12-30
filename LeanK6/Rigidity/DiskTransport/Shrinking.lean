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

public import LeanK6.Rigidity.DiskTransport.Blend

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

variable {C : Tree m} {x : Stable m r} {Y : Type*} [TopologicalSpace Y]
variable (c : Moduli.Chart C x) (p : C(Y,C.Shape)) (g : C.Node → Germ Y)

theorem Germ.Regular.mono {f : Germ Y} {ρ δ : ℝ} (h : f.Regular ρ) (le : δ ≤ ρ) :
    f.Regular δ :=
  fun y => ⟨fun _ hz => (h y).1 _ (hz.trans le),
    (h y).2.mono (Metric.closedBall_subset_closedBall le)⟩

def coordinates (q : Y × ℂ) : C.Data :=
  (p q.1,fun V => (g V).value q)

theorem coordinates_zero (y : Y) : coordinates p g (y,0) = (p y,0) :=
  Prod.ext rfl (funext fun V => (g V).zero y)

theorem coordinates_continuous {q : Y × ℂ} (h : ∀ V, ContinuousAt (g V).value q) :
    ContinuousAt (coordinates p g) q :=
  (p.continuous.comp continuous_fst).continuousAt.prodMk_nhds (continuousAt_pi.mpr h)

structure Small (ρ : ℝ) : Prop where
  pos : 0 < ρ
  regular : ∀ V, (g V).Regular ρ
  mem : ∀ y z, ‖z‖ ≤ ρ → coordinates p g (y,z) ∈ c.domain

theorem shrink [CompactSpace Y] (h : ∀ y, (p y,0) ∈ c.domain) :
    ∃ ρ, Small c p g ρ := by
  obtain ⟨δ,hδ,b⟩ := uniform_image (coordinates p g) c.domain_open
    (fun y => coordinates_continuous p g fun V => ((g V).chart y).self_of_nhds.1)
    (fun y => by rw [coordinates_zero]; exact h y)
  have R : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ V, (g V).Regular ρ := by
    rw [eventually_all]
    intro V
    obtain ⟨s,hs,H⟩ := (g V).shrink
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with ρ hρ
    exact H.mono (le_of_lt hρ)
  have t : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  have d : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  obtain ⟨ρ,hρ,h,le⟩ := (t.and (R.and d)).exists
  exact ⟨ρ,hρ,h,fun y z hz => b y z (hz.trans (le_of_lt le))⟩

variable (f : C.Node → Germ Y) (e : ∀ V, (g V).derivative = (f V).derivative)

def interpolate (V : C.Node) := (g V).blend (f V) (e V)

def constantShape (p : C(Y,C.Shape)) : C(I × Y,C.Shape) :=
  ⟨fun q => p q.2,p.continuous.comp continuous_snd⟩

theorem shrink_between [CompactSpace Y] (h : ∀ y, (p y,0) ∈ c.domain) :
    ∃ ρ, Small c (constantShape p) (interpolate g f e) ρ :=
  shrink _ _ _ fun q => h q.2

namespace Small
variable {c p g} {ρ : ℝ} (w : Small c p g ρ)

include w in
theorem continuous (y : Y) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ContinuousAt (coordinates p g) (y,z) :=
  coordinates_continuous p g fun V => ((w.regular V y).1 z hz).1

include w in
theorem nonzero (y : Y) {z : ℂ} (hz : ‖z‖ ≤ ρ) (ne : z ≠ 0) (V : C.Node) :
    (coordinates p g (y,z)).2 V ≠ 0 :=
  (g V).regular_ne (w.regular V) y hz ne

end Small

end LeanK6.Divisibility.RootForms.Collar
end
