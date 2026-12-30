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
public import LeanK6.SphereIntegrality.ComplexAnalysis.ArcProject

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
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {x : E} {a b : E → ℂ} {P : E → Prop}

variable {s : Finset (E → ℂ)}

theorem chart_reduce [FiniteDimensional ℂ F] (k : ArcProperty F)
    (p : ∀ g ∈ s, Hol g x) (l : Hol b x) (m : a ∈ s)
    (h : ∃ᶠ y in 𝓝[≠] x, cell s b y) (e : (F × ℂ) ≃L[ℂ] E)
    (q : ∀ᶠ z in 𝓝[≠] (0:ℂ), a (x+e (0,z)) ≠ 0) : Arc (cell s b) x := by
  let u := fun y => x + e y
  let v := fun y => e.symm (y-x)
  have u₀ : u 0 = x := by simp [u]
  have c : Hol u 0 := (Hol.const _).add (Hol.clm e.toContinuousLinearMap)
  have r : Function.Injective u := fun _ _ t => e.injective (add_left_cancel t)
  let T := s.image (· ∘ u)
  have d : cell T (b ∘ u) = cell s b ∘ u := by
    ext y
    simp [cell,T,Function.comp_def]
  have j : ∃ᶠ y in 𝓝[≠] 0, cell T (b ∘ u) y := by
    rw [d,freq_ne]
    have t : Tendsto v (𝓝 x) (𝓝 0) := by
      simpa [v] using (show Continuous v by unfold v; fun_prop).tendsto x
    apply t.frequently
    refine (freq_ne.mp h).mono fun y w => ?_
    have o : u (v y) = y := by simp [u,v]
    exact ⟨fun z => w.1 (o.symm.trans ((congrArg u z).trans u₀)),by
      rw [Function.comp_apply,o]; exact w.2⟩
  have t : Arc (cell T (b ∘ u)) 0 := by
    refine arc_project (f := a ∘ u) k ?_ (l.comp_of_eq c u₀) (Finset.mem_image_of_mem _ m) j q
    intro g i
    obtain ⟨f,n,rfl⟩ := Finset.mem_image.mp i
    exact (p _ n).comp_of_eq c u₀
  rw [d] at t
  exact t.push c u₀ r

theorem cell_line (l : Hol b x) (h : ∃ᶠ y in 𝓝[≠] x, cell s b y)
    (q : ∀ g ∈ s, ∀ᶠ y in 𝓝[≠] x, g y = 0) : Arc (cell s b) x := by
  obtain ⟨v,t,u⟩ := direction l (h.mono fun _ r => r.1)
  have c : Tendsto (fun w : ℂ => x+w • v) (𝓝[≠] 0) (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨(ray_tendsto x v).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ k => ray_ne t k⟩
  refine ⟨_,ray_hol x v 0,by simp,?_⟩
  filter_upwards [u,c.eventually ((eventually_all_finset s).mpr q),eventually_mem_nhdsWithin]
    with _ d e n using ⟨ray_ne t n,d,e⟩

theorem arc_induction [FiniteDimensional ℂ E] (n : ℕ) (a : finrank ℂ E = n) : ArcProperty E := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    intro P x t u
    obtain ⟨s,b,c,d,h,j⟩ := t.isolate u
    refine Arc.mono (P := cell s b) ?_ (j.mono fun _ w k => w k.1 k.2)
    by_cases z : ∃ g ∈ s, ∃ᶠ y in 𝓝[≠] x, g y ≠ 0
    · obtain ⟨g,m,r⟩ := z
      obtain ⟨v,v₀,v₁⟩ := direction (c _ m) r
      obtain ⟨Y,i,l,f,e,k,w⟩ := chart_exists v₀
      refine chart_reduce (ih _ (k.trans_eq a) rfl) c d m h e ?_
      simp only [w]
      exact v₁
    apply cell_line d h
    intro g m
    exact (not_frequently.mp (show ¬∃ᶠ y in 𝓝[≠] x, g y ≠ 0 from
      fun e => z ⟨g,m,e⟩)).mono fun _ v => not_not.mp v

theorem arc_selection [FiniteDimensional ℂ E] (t : Decided P x)
    (u : ∃ᶠ y in 𝓝[≠] x, P y) : Arc P x := arc_induction _ rfl P x t u

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
