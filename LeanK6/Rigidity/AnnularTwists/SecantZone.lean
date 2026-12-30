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

public import LeanK6.Rigidity.AnnularTwists.Secant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open CompactDiffeo

namespace Secant

variable {U : Set TwoSphere} {G : ℂ → ℂ} {p : TwoSphere}
  {x y z w : ℂ} {a b Q : ℝ}

theorem component (f : Fixed U G) (op : IsOpen U) (hp : p ∈ U)
    (h : x ≠ y) (k : z ≠ w)
    (hx : (x : TwoSphere) ∈ connectedComponentIn U p)
    (hy : (y : TwoSphere) ∈ connectedComponentIn U p)
    (hz : (z : TwoSphere) ∈ connectedComponentIn U p)
    (hw : (w : TwoSphere) ∈ connectedComponentIn U p) :
    winding f.regular.alexander x y = winding f.regular.alexander z w := by
  let V : Fin 2 → Set ℂ := fun _ => OnePoint.some ⁻¹' connectedComponentIn U p
  obtain ⟨q⟩ := Rotate.cell_joined V (fun _ => component_away op hp)
    (fun _ => (open_component op p).preimage OnePoint.continuous_coe)
    ⟨pair h,Fin.forall_fin_two.mpr ⟨hx,hy⟩⟩ ⟨pair k,Fin.forall_fin_two.mpr ⟨hz,hw⟩⟩
  let r : Path (pair h) (pair k) := q.map continuous_subtypeVal
  have fix (s : I) (i : Fin 2) : G ((r s).val i) = (r s).val i :=
    f.fixed _ (connectedComponentIn_subset U p ((q s).property i))
  refine Index.hom (clear f.regular.alexander r) ?_ ?_ ?_
  · intro s
    simp only [box,alexander,shrink_start,shrink_finish,id_eq,fix]
  · intro t
    rw [box,r.source]
    rfl
  intro t
  rw [box,r.target]
  rfl

theorem origin (D : Distortion G Q) (t : I) : shrink G t 0 = 0 := by
  have h := (Fixed.shrink_bounds D.gt D.bound t 0).1
  rw [norm_zero,mul_zero] at h
  exact norm_le_zero_iff.mp h

theorem inner_value (f : Fixed U G) (h : Zone U a b) (D : Distortion G Q)
    (op : IsOpen U) (hy : (y : TwoSphere) ∈ U)
    (hxy : x ≠ y) (hx : (x : TwoSphere) ∈ connectedComponentIn U ↑y)
    (e : ((0 : ℂ) : TwoSphere) ∈ connectedComponentIn U ↑y) :
    winding f.regular.alexander x y =
      Index.ind (fun t => shrink G t ((a/2:ℝ):ℂ)) := by
  have ha := half_pos h.positive
  have hz : (((a/2:ℝ):ℂ) : TwoSphere) ∈ connectedComponentIn U ↑y := by
    rw [connectedComponentIn_eq e]
    apply h.near
    rw [Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact half_lt_self h.positive
  rw [component f op hy hxy (Complex.ofReal_ne_zero.mpr ha.ne') hx
    (mem_connectedComponentIn hy) hz e]
  simp only [winding,alexander,origin D,sub_zero]

theorem outer_value (f : Fixed U G) (h : Zone U a b)
    (op : IsOpen U) (hy : (y : TwoSphere) ∈ U)
    (hxy : x ≠ y) (hx : (x : TwoSphere) ∈ connectedComponentIn U ↑y)
    (e : ∞ ∈ connectedComponentIn U ↑y) :
    winding f.regular.alexander x y = 0 := by
  obtain ⟨z,w,k,hz,hw⟩ := far_pair (h.positive.trans_le h.le)
  have mem (u : ℂ) (hu : b ≤ ‖u‖) : (u : TwoSphere) ∈ connectedComponentIn U ↑y := by
    rw [connectedComponentIn_eq e]
    exact h.farOut _ hu
  rw [component f op hy hxy k hx (mem_connectedComponentIn hy) (mem z hz) (mem w hw)]
  exact stationary (L:=f.regular.alexander) (fun t => f.outside h t _ hz) (fun t => f.outside h t _ hw)

end Secant

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
