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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCTangent
public import LeanK6.Rigidity.Cohomology.Geometry.SNCWinding
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.AnalyticCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.ProjectiveChart
open Filter
open scoped Topology
variable {I : Type*} [Fintype I]

/-- On an affine point any nonzero pivot recovers the usual coordinate
by dividing two ratios in its column. -/
theorem affine_pivot (x : I → ℂ) (k : Option I) (hk : affine x k k ≠ 0) (i : I) :
    (affine x none k / affine x k k) ≠ 0 ∧
    (affine x (some i) k / affine x k k) /
      (affine x none k / affine x k k) = x i := by
  rw [affine_apply,pi_apply] at hk
  have w : homogenize x k ≠ 0 := by
    intro e
    simp [e] at hk
  have s := sum_mul_star_ne_zero _ (homogenize_ne_zero x)
  have d : affine x none k ≠ 0 := by
    rw [affine_apply,pi_apply]
    exact div_ne_zero (mul_ne_zero one_ne_zero (star_ne_zero.mpr w)) s
  refine ⟨div_ne_zero d (by simpa only [affine_apply,pi_apply] using hk),?_⟩
  have hkk : affine x k k ≠ 0 := by simpa only [affine_apply,pi_apply] using hk
  rw [div_div_div_cancel_right₀ hkk,affine_apply,pi_apply,pi_apply,
    div_div_div_cancel_right₀ s]
  change x i * star (homogenize x k) / (1 * star (homogenize x k)) = x i
  rw [one_mul,mul_div_cancel_right₀ _ (star_ne_zero.mpr w)]

/-- Holomorphicity in a standard projective chart without a regularity hypothesis on the
entries of the Hermitian matrix. -/
def ChartAnalyticAt (M : ℂ → Option I → Option I → ℂ) (t : ℂ) : Prop :=
  ∃ k : Option I, M t k k ≠ 0 ∧
    ∀ l : Option I, AnalyticAt ℂ (fun u => M u l k / M u k k) t

omit [Fintype I] in
theorem pivot_near {M : ℂ → Option I → Option I → ℂ} {t : ℂ} {k : Option I}
    (hk : M t k k ≠ 0) (ha : AnalyticAt ℂ (fun u => M u k k / M u k k) t) :
    ∀ᶠ u in 𝓝 t, M u k k ≠ 0 := by
  have h : (fun u => M u k k / M u k k) t ≠ 0 := by change M t k k / M t k k ≠ 0; rw [div_self hk]; exact one_ne_zero
  filter_upwards [ha.continuousAt.eventually_ne h] with u hu
  intro e
  apply hu
  simp [e]

end LeanK6.ProjectiveChart

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Topology LeanK6.ProjectiveChart
open SNC
open scoped Classical Topology
set_option maxHeartbeats 1200000

section FillPin
variable {M : Type} [Fintype M] {F : Type*} [TopologicalSpace F] (z : F) (i : M)

def fullPin : C(Disk, Poly M false × F) :=
  ⟨fun t => (fun j => if j=i then t else SNC.forget M (SNC.middle M) j,z),
   (continuous_pi fun j => by by_cases hj : j=i <;>
      simp only [hj,↓reduceIte] <;> first | exact continuous_id | exact continuous_const).prodMk continuous_const⟩

def diskOfHole (t : Hole) : Disk :=
  ⟨t.val,t.property.1,fun h => Bool.noConfusion h⟩

def extendDisk (t : ℂ) : Disk :=
  if H : t ∈ window false then ⟨t,H⟩ else ⟨0,by simp [window]⟩

theorem extendDisk_coe (t : Disk) : extendDisk t.val = t :=
  dite_eq_left t.property

theorem extendDisk_hole (t : Hole) : extendDisk t.val = diskOfHole t :=
  extendDisk_coe (diskOfHole t)

end FillPin

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end

noncomputable section
namespace LeanK6.ProjectiveChart
open Set Filter Topology
open scoped BigOperators Topology Classical
variable {X I J : Type*} [TopologicalSpace X] [Fintype I] [Fintype J]

variable (u : C(X,{w : I → ℂ // w ≠ 0})) (v : C(X,{w : J → ℂ // w ≠ 0}))

/-- Analyticity in the source projective chart transports to the chart
at the left component of the same pivot. No matrix entry is assumed analytic. -/
theorem partialTraceLeft_analytic_ratios
    {F : ℂ → I × J → I × J → ℂ} {a : ℂ}
    (cl : ∀ᶠ t in 𝓝 a, F t ∈ projectiveClosure (segre u v))
    {k : I × J} (nk : F a k k ≠ 0)
    (analytic : ∀ r, AnalyticAt ℂ (fun t => F t r k / F t k k) a) :
    partialTraceLeft I J (F a) k.1 k.1 ≠ 0 ∧
      ∀ i, AnalyticAt ℂ
        (fun t => partialTraceLeft I J (F t) i k.1 / partialTraceLeft I J (F t) k.1 k.1) a := by
  refine ⟨partialTraceLeft_pivot_nonzero u v (mem_of_mem_nhds (s := {t | F t ∈ projectiveClosure (segre u v)}) cl) nk,?_⟩
  intro i
  apply (analytic (i,k.2)).congr
  have nz : ∀ᶠ t in 𝓝 a, F t k k ≠ 0 := by
    have z : (fun t => F t k k / F t k k) a ≠ 0 := by
      change F a k k / F a k k ≠ 0
      rw [div_self nk]
      exact one_ne_zero
    filter_upwards [(analytic k).continuousAt.eventually_ne z] with t ht
    exact fun e => ht (by simp [e])
  filter_upwards [cl,nz] with t ht nt
  exact (partialTraceLeft_pivot_ratio u v ht nt i).symm

omit u v in
theorem partialTraceLeft_chartAnalyticAt {L : Type*} [Fintype L]
    (u : C(X,{w : Option L → ℂ // w ≠ 0})) (v : C(X,{w : J → ℂ // w ≠ 0}))
    {F : ℂ → (Option L × J) → (Option L × J) → ℂ} {a : ℂ}
    (cl : ∀ᶠ t in 𝓝 a, F t ∈ projectiveClosure (segre u v))
    (an : ∃ k : Option L × J, F a k k ≠ 0 ∧
      ∀ r, AnalyticAt ℂ (fun t => F t r k / F t k k) a) :
    ChartAnalyticAt (fun t => partialTraceLeft (Option L) J (F t)) a := by
  obtain ⟨k,nk,ak⟩ := an
  exact ⟨k.1,partialTraceLeft_analytic_ratios u v cl nk ak⟩

end LeanK6.ProjectiveChart
end
