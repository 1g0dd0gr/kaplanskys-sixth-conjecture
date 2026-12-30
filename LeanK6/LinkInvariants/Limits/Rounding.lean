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

public import LeanK6.LinkInvariants.Limits.Straight

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Regularization

variable {v w : C → Fin n → E3} {ε : ℝ}

theorem rounding_family [TopologicalSpace I] {A : I → ℝ} (a : Continuous A)
    (u : ∀ i, A i ∈ Icc (0 : ℝ) (1/4))
    (e : ∀ i, Embedded (fun c => curve (v c) (A i)))
    (z : ∀ c t, LinearIndependent ℝ ![roundedDirection (v c) t,roundedField (w c) t]) :
    Family (fun i c => curve (v c) (A i)) (fun i c => stripe (w c) (A i)) := by
  refine Family.of_chart (fun _ _ => periodic_curve _ _) (fun _ _ => periodic_stripe _ _)
    e (fun c => continuous_iff_continuousAt.mpr fun y => ?_) (fun c => ?_)
    (fun i c t => rounding_chart u (u i) (z c) (a.tendsto i) t)
  · exact curve_tends _ (u _) ((a.tendsto _).comp (continuous_fst.tendsto y))
      (continuous_snd.tendsto y) (Eventually.of_forall fun _ => u _)
  exact (continuous_polygonFin (w c)).comp (continuous_trimmed n a u)

theorem constant_family {p : MeshState C n} (z : Admissible p) :
    Family (fun _ : Unit => polylines p.1) (fun _ : Unit => polylines p.2) := by
  have h := rounding_family (v:=p.1) (w:=p.2) (A:=fun _ : Unit => 0) continuous_const
    (fun _ => ⟨le_rfl,by norm_num⟩)
    (by simp only [curve_zero]; exact fun _ => z.embedded) z.framed
  simp only [curve_zero,stripe_zero] at h
  exact h

theorem rounded_admissible (q : FramedRounding v w ε) : Admissible (v,w) := by
  refine ⟨q.polygon.count,q.polygon.embedded,fun c t => ?_⟩
  simpa only [linearPath_zero] using (q.compatible c).alignment 0 t

theorem entire_rounding (q : FramedRounding v w ε) :
    Family (fun i : Icc (0:ℝ) ε => fun c => curve (v c) i)
      (fun i => fun c => stripe (w c) i) := by
  refine rounding_family continuous_subtypeVal
    (fun i => ⟨i.property.1,i.property.2.trans q.width.2⟩) ?_ (rounded_admissible q).framed
  rintro ⟨a,u,h⟩
  rcases u.eq_or_lt with rfl|p
  · simp only [curve_zero]
    exact q.polygon.embedded
  have g : Rounding v a := ⟨q.polygon,_,q.disks.choose_spec.narrow ⟨p,h⟩⟩
  exact g.embedded

theorem continuous_stripe (w : Fin n → E3) (h : Width ε) : Continuous (stripe w ε) := by
  have e := continuous_trimmed n (A:=fun _ : Unit => ε) continuous_const
    (fun _ => ⟨h.1.le,h.2⟩)
  exact (continuous_polygonFin w).comp (e.comp (continuous_const (y:=()).prodMk continuous_id))

theorem vector_rounding (q : FramedRounding v w ε) :
    Family (fun _ : unitInterval => fun c => curve (v c) ε)
      (fun u c => linearPath (stripe (w c) ε) (curve (w c) ε) u) := by
  refine Family.of_deriv (fun _ _ => periodic_curve _ _)
    (fun u _ => periodic_linearPath (periodic_stripe _ _) (periodic_curve _ _) u)
    (fun _ => q.embedded) (fun c => (curve_smooth (v c) q.width).continuous.comp continuous_snd)
    (fun c => ?_)
    (fun _ c => (curve_smooth (v c) q.width).differentiable one_ne_zero)
    (fun c => (curve_smooth (v c) q.width).continuous_deriv_one.comp continuous_snd) ?_
  · exact continuous_linearPath (continuous_stripe (w c) q.width) (curve_smooth (w c) q.width).continuous
  intro u c t
  obtain ⟨s,rfl⟩ := surjective_sync n ε t
  rw [deriv_sync _ q.width,linearPath,stripe_sync q.width]
  exact (q.compatible c).alignment u s

end LeanK6.Divisibility.LinkLimit
end

