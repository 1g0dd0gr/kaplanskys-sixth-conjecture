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
public import LeanK6.SphereIntegrality.NormDeformations.Vertical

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

attribute [local instance] vertical
namespace Models
variable {pr : ProperOn Γ X} {co : Transversal Γ (univ : Set X)}

theorem unique (m : Models ρ N M R) (pr : ProperOn Γ X) (co : Transversal Γ (univ : Set X)) :
    let _ := normAction ρ n
    (height pr co).Unique (Good N M) R := by
  let _ := normAction ρ n
  dsimp only
  rintro r _ hr f _ ⟨x,v⟩ e F H a b
  change ‖v‖ = r at e
  subst r
  exact (m.sorted x v hr).unique (m.regular x).self_of_nhds
    a.self_of_nhds.1.1 b.self_of_nhds.1.1 (by
      filter_upwards [a,b] with z az bz h
      rcases h with lt|⟨_,z₀⟩
      · exact (az.2 lt).trans (bz.2 lt).symm
      · exact (az.1.2 z₀).trans (bz.1.2 z₀).symm)

theorem continues (m : Models ρ N M R) (pr : ProperOn Γ X) (co : Transversal Γ (univ : Set X)) :
    let _ := normAction ρ n
    (height pr co).Continues (Good N M) R := by
  let _ := normAction ρ n
  dsimp only
  rintro r _ hr f hf ⟨x,v⟩ e
  change ‖v‖ = r at e
  subst r
  have near := (continuous_fst.tendsto (x,v)).eventually (m.similar x)
  by_cases p : v = 0
  · subst v
    refine ⟨(M x).val,?_⟩
    filter_upwards [near,(continuous_fst.tendsto (x,0)).eventually ((m.regular x).self_of_nhds.2.1)]
      with z s o
    refine ⟨⟨s.symm.fits ⟨LinearEquiv.refl _ _,.rfl⟩,?_⟩,?_⟩
    · intro a
      change (M x).val (z.1,z.2) = _
      rw [a,Model.at_zero o,m.base x]
    · intro a
      rw [norm_zero] at a
      exact False.elim ((norm_nonneg z.2).not_gt a)
  have k : ∀ᶠ z in 𝓝 (x,v), ‖z.2‖ < ‖v‖ → (M x).Fits z f := by
    filter_upwards [near] with z s h
    exact s.fits (hf z h).1.1
  obtain ⟨G,g⟩ := (m.sorted x v hr).extend p (m.regular x) k
  refine ⟨G,?_⟩
  filter_upwards [near,g,(continuous_snd.tendsto (x,v)).eventually (eventually_ne_nhds p)]
    with z s gz nz
  exact ⟨⟨s.symm.fits gz.1,fun z₀ => (nz z₀).elim⟩,gz.2⟩

theorem solve [ContinuousConstSMul Γ X] [T2Space X] [LocallyCompactSpace X] [Nonempty X]
    (m : Models ρ N M R) (pr : ProperOn Γ X) (co : Transversal Γ (univ : Set X))
    (p : 0 < R) : Nonempty (Solution ρ N M R) := by
  let _ := normAction ρ n
  let _ : ContinuousConstSMul Γ (X × ℂ) := vertical_cont
  have : Nonempty (Bld K W n) := ⟨N (Classical.arbitrary X)⟩
  obtain ⟨F,hF⟩ := Height.solve m.inv (m.unique pr co) (m.continues pr co) p.le
  refine ⟨F,fun x v hv => (hF (x,v) hv).1.1,
    fun x => (hF (x,0) (show ‖(0:ℂ)‖ < R by rwa [norm_zero])).1.2 rfl,?_⟩
  intro g x v hv u
  have a : F (g • x,v) = Bld.act (linear ρ g) (F (x,v)) := (hF (x,v) hv).2 g
  rw [a]
  exact push_val _ _ u

end Models

end Tilt
end SphereIntegrality
end
