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
public import LeanK6.SphereIntegrality.NormDeformations.Compare
public import LeanK6.SphereIntegrality.NormDeformations.DiskFrame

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
open Set HarmonicMaps Metric
variable {K W X : Type} [TopologicalSpace X] [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ}
open Module
variable {Γ : Type} [Group Γ] [MulAction Γ X]
    {ρ : Γ →* End K W} {N : X → Bld K W n} {M : X → Model X K W n} {R : ℝ}

namespace Solution
open Polar

theorem flat (u : Solution ρ N M R) (m : Models ρ N M R) (x : X) :
    FlatDisk (fun v => u.F (x,v)) (fun i => (M x).w i x) R := by
  intro v hv
  obtain ⟨L,h⟩ := u.fits x v hv
  exact ⟨_,h.flat (m.regular x).self_of_nhds.ortho⟩

theorem polar {K' : Type} [NontriviallyNormedField K'] [IsUltrametricDist K']
    {ρ' : Γ →* End K' (Vec n K')} {N' : X → Bld K' (Vec n K') n}
    {M' : X → Model X K' (Vec n K') n} {P : ℝ}
    (u : Solution ρ' N' M' (wideRadius n R)) (m : Models ρ' N' M' (wideRadius n R))
    (x : X) (p : 0 ≤ R) (card : Fintype.card (M' x).ι ≤ n)
    (labels : ∀ i, ∃ r, (M' x).w i x = phase P r) :
    ∃ Q : Polar n K', Q.Represents P R (fun v => (u.F (x,v)).val) := by
  obtain ⟨b,q,l,h⟩ := (u.flat m x).frame_any p card
  choose a g using labels
  refine ⟨⟨b,q,a ∘ l⟩,fun v hv => ?_⟩
  simpa only [g,Function.comp_apply] using h v hv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {c : E → X} {v : ℂ}

omit [NormedSpace ℝ E] in
theorem in_chart (u : Solution ρ N M R) (g : ContinuousAt c z) (e : ‖v‖ < R) :
    ((M (c z)).pull c).Fits (z,v) (fun a => u.F (c a.1,a.2)) := by
  obtain ⟨L,h⟩ := u.fits (c z) v e
  have k : Tendsto (fun y : E × ℂ => (c y.1,y.2)) (𝓝 (z,v)) (𝓝 (c z,v)) :=
    (g.tendsto.comp (continuous_fst.tendsto (z,v))).prodMk_nhds (continuous_snd.tendsto _)
  exact ⟨L,k.eventually h⟩

omit [NormedSpace ℝ E] in
theorem around (u : Solution ρ N M R) (m : Models ρ N M R)
    (g : ∀ᶠ y in 𝓝 z, ContinuousAt c y) (e : ‖v‖ < R) :
    ∀ᶠ y in 𝓝 z, ((M (c z)).pull c).Fits (y,v) (fun a => u.F (c a.1,a.2)) := by
  filter_upwards [g,g.self_of_nhds.eventually (m.similar (c z))] with y gy sy
  obtain ⟨L,h⟩ := sy.fits (u.fits (c y) v e)
  have k : Tendsto (fun z : E × ℂ => (c z.1,z.2)) (𝓝 (y,v)) (𝓝 (c y,v)) :=
    (gy.tendsto.comp (continuous_fst.tendsto (y,v))).prodMk_nhds (continuous_snd.tendsto _)
  exact ⟨L,k.eventually h⟩

theorem variation {K' : Type} [NontriviallyNormedField K'] [IsUltrametricDist K']
    {ρ' : Γ →* End K' (Vec n K')} {N' : X → Bld K' (Vec n K') n}
    {M' : X → Model X K' (Vec n K') n} {P θ B : ℝ}
    {Q : X → Polar n K'} (u : Solution ρ' N' M' (wideRadius n R))
    (m : Models ρ' N' M' (wideRadius n R))
    (rep : ∀ x, (Q x).Represents P R (fun v => (u.F (x,v)).val))
    (p : 0 < P) (r : 0 < R) (θ₀ : 0 < θ) (wide : ∀ a, ‖focus P a‖ < R)
    (g : ∀ᶠ y in 𝓝 z, ContinuousAt c y)
    (l : ((M' (c z)).pull c).Lifted z P) (t : ((M' (c z)).pull c).Tuned z P R B θ) :
    Labeled (Q ∘ c) z P ∧ Variation (fun y v => (u.F (c y,v)).val) z P R (B+1) θ := by
  have e := wide_large n r.le
  have a := (m.regular (c z)).self_of_nhds.pull g.self_of_nhds
  refine ⟨l.label p r a (u.around m g (v := 0) (by rw [norm_zero]; exact r.trans e))
    (fun y => rep (c y)),?_⟩
  exact (t.fitted (F := fun z => u.F (c z.1,z.2)) a
    (fun _ h => u.in_chart g.self_of_nhds (h.trans_lt e))).variation r.le θ₀ wide

end Solution

end Tilt
end SphereIntegrality
end
