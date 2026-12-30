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

public import LeanK6.Moduli.Stacks.EtaleCharts.TangentRank
public import LeanK6.Moduli.Stacks.EtaleCharts.Inverse
public import LeanK6.Moduli.Stacks.EtaleCharts.FormalDual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Filter Topology
open scoped ContDiff

namespace LocalChart

variable {X : Affine} {n : ℕ} {x : X.C} (c : LocalChart X n x)

theorem differential_mem (v : CoordSpace n) :
    fderiv ℂ (fun z => (c.e z).val) 0 v ∈ X.tangentSpace x := by
  intro j
  rw [← PolynomialData.derivative]
  have eq : PolynomialData.value (X.eqn j) ∘ (fun z => (c.e z).val) =
      Function.const (CoordSpace n) (0 : ℂ) :=
    funext fun z => (c.e z).property j
  have t := fderiv_comp (𝕜 := ℂ) (f := fun z => (c.e z).val) 0
    (PolynomialData.diff (X.eqn j) _) ((c.analytic c.source).differentiableAt (by simp))
  rw [eq,fderiv_const,c.centre] at t
  exact DFunLike.congr_fun t.symm v

def differential : CoordSpace n →ₗ[ℂ] X.tangentSpace x :=
  (fderiv ℂ (fun z => (c.e z).val) 0).toLinearMap.codRestrict
    (X.tangentSpace x) c.differential_mem

theorem coord_differential (v : CoordSpace n) :
    fderiv ℂ c.coord x.val (c.differential v).val = v := by
  have he : c.coord ∘ (fun z => (c.e z).val) =ᶠ[𝓝 0] id :=
    (c.e.open_source.eventually_mem c.source).mono fun _ h => c.inverse h
  have t := fderiv_comp (𝕜 := ℂ) (f := fun z => (c.e z).val) (g := c.coord) 0
    ((c.coord_smooth _ (c.e.map_source c.source)).differentiableAt (by simp))
    ((c.analytic c.source).differentiableAt (by simp))
  rw [he.fderiv_eq,fderiv_id,c.centre] at t
  exact DFunLike.congr_fun t.symm v

theorem differential_injective : Function.Injective c.differential :=
  Function.LeftInverse.injective (g := fun v : X.tangentSpace x => fderiv ℂ c.coord x.val v.val)
    c.coord_differential

theorem differential_bijective_iff : Function.Bijective c.differential ↔ TangentDim X x n := by
  constructor
  · intro h
    exact (LinearEquiv.ofBijective c.differential h).finrank_eq.symm.trans
      finrank_euclideanSpace_fin
  · intro h
    have e : Module.finrank ℂ (CoordSpace n) = Module.finrank ℂ (X.tangentSpace x) :=
      finrank_euclideanSpace_fin.trans (Eq.symm h)
    exact ⟨c.differential_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp c.differential_injective⟩

theorem differential_transition {m : ℕ} (d : LocalChart X m x) (v : CoordSpace m) :
    c.differential (fderiv ℂ (fun z => c.coord (d.e z).val) 0 v) = d.differential v := by
  let φ := fun z => c.coord (d.e z).val
  have hφ : DifferentiableAt ℂ φ 0 := by
    exact DifferentiableAt.comp (f := fun z => (d.e z).val) (g := c.coord) 0
      (by rw [d.centre]; exact (c.coord_smooth _ c.target).differentiableAt (by simp))
      ((d.analytic d.source).differentiableAt (by simp))
  have h0 : φ 0 = 0 := by unfold φ; rw [d.centre,c.coord_centre]
  have t := (d.e.continuousAt d.source).tendsto
  rw [d.centre] at t
  have he : (fun z => (c.e z).val) ∘ φ =ᶠ[𝓝 0] fun z => (d.e z).val := by
    filter_upwards [t (c.e.open_target.mem_nhds c.target)] with z hz
    exact congrArg Subtype.val (c.recover hz)
  have eq := fderiv_comp (𝕜 := ℂ) (f := φ) (g := fun z => (c.e z).val) 0
    (by rw [h0]; exact (c.analytic c.source).differentiableAt (by simp)) hφ
  rw [he.fderiv_eq,h0] at eq
  exact Subtype.ext (DFunLike.congr_fun eq.symm v)

include c in
theorem tangentDim {m : ℕ} (h : Smooth X m) : TangentDim X x n := by
  let d := h.chart x
  refine c.differential_bijective_iff.mp ⟨c.differential_injective,fun w => ?_⟩
  obtain ⟨v,rfl⟩ := (d.differential_bijective_iff.mpr (h.tangentDim x)).surjective w
  exact ⟨_,c.differential_transition d v⟩

def tangentEquiv (h : TangentDim X x n) : CoordSpace n ≃ₗ[ℂ] X.tangentSpace x :=
  LinearEquiv.ofBijective c.differential (c.differential_bijective_iff.mpr h)

theorem tangentEquiv_apply (h : TangentDim X x n) (v : CoordSpace n) :
    (c.tangentEquiv h v).val = fderiv ℂ (fun z => (c.e z).val) 0 v := rfl

theorem tangentEquiv_symm_apply (h : TangentDim X x n) (v : X.tangentSpace x) :
    (c.tangentEquiv h).symm v = fderiv ℂ c.coord x.val v.val := by
  obtain ⟨u,rfl⟩ := (c.tangentEquiv h).surjective v
  rw [LinearEquiv.symm_apply_apply]
  exact (c.coord_differential u).symm

def jetEquiv (h : TangentDim X x n) :
    CoordSpace n ≃ {p : X.Pt (DualNumber ℂ) // Affine.push Formal.π p = x} :=
  (c.tangentEquiv h).toEquiv.trans (Affine.jetEquiv x)

theorem velocity_jetEquiv (h : TangentDim X x n) (v : CoordSpace n) :
    Affine.velocity (c.jetEquiv h v).val = fderiv ℂ (fun z => (c.e z).val) 0 v := rfl

end LocalChart

end LeanK6.Divisibility.Algebraic
end
