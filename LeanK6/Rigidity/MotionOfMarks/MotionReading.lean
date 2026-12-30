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

public import LeanK6.Rigidity.MotionOfMarks.MotionFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z}

namespace StableSections
variable (S : T.StableSections)
  (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)

theorem mark_generic (i : J) (t : ball (0 : ℂ) S.radius) (nt : t.val ≠ 0) :
    S.onGraph i t = T.graphSmooth A nt ↑(z i t.val) := by
  apply (T.graphSmooth A nt).symm.injective
  rw [Homeomorph.symm_apply_apply]
  change T.globalCoord (T.rootComponent A) t.val nt ((S.onGraph i t).val (T.rootComponent A)) = _
  rw [S.generic_val A i t nt]
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  change (T.root_active A).center t.val + t.val ^ T.splitDepth Finset.univ * z i t.val = _
  have u : (T.root_active A).center t.val = 0 := by
    rw [Active.center,T.root_splitDepth A]
    simp [jet]
  rw [u,T.root_splitDepth A,pow_zero,one_mul,zero_add]

variable {α : Type*} (w : List α) (e : Fin w.length ≃ J) (v : J → ℂ → ℂ)
  {r : ℝ} {x : Ordered w.length} (q : Path x x)

def Traces (r : ℝ) {x : Ordered w.length} (q : Path x x) : Prop :=
  ∀ u, ∃ (t : ball (0 : ℂ) S.radius) (nt : t.val ≠ 0),
    t.val = (r:ℂ) * (positiveCircle u : ℂ) ∧
      ∀ i, S.onGraph (e i) t = T.graphSmooth A nt ↑((q u).1.val i) ∧
        ((q u).2 i).val = v (e i) t.val

theorem traces (hr : 0 < r) (lt : r < S.radius) (h : Reads w e z v r q) :
    S.Traces A w e v r q := by
  intro u
  have m : (r:ℂ) * (positiveCircle u : ℂ) ∈ ball (0 : ℂ) S.radius := by
    simpa [mem_ball,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using! lt
  have n : (r:ℂ) * (positiveCircle u : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero _)
  refine ⟨⟨_,m⟩,n,rfl,fun i => ⟨?_,(h u i).2⟩⟩
  rw [(h u i).1]
  exact S.mark_generic A _ _ n

theorem Traces.eq (h : S.Traces A w e v r q) {R : ℝ} (ok : T.Valid R)
    (frames : C(Parameter R, Frames w.length))
    (hv : ∀ t i, (frames t i).val = v (e i) t.val)
    {y : Parameter R} (p : Path y y) (pos : ∀ u, (p u).val = (r:ℂ)*(positiveCircle u:ℂ)) (u : I) :
    q u = (p.map (T.framedMark e ok frames).continuous) u := by
  obtain ⟨t,n,l,g⟩ := h u
  change q u = T.framedMark e ok frames (p u)
  apply Prod.ext
  · apply Subtype.ext
    funext i
    rw [framedMark_position,pos,←l]
    exact OnePoint.coe_injective ((T.graphSmooth A n).injective
      ((g i).1.symm.trans (S.mark_generic A _ _ n)))
  funext i
  apply Subtype.ext
  change ((q u).2 i).val = (frames (p u) i).val
  rw [hv,pos,←l]
  exact (g i).2
end StableSections

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
