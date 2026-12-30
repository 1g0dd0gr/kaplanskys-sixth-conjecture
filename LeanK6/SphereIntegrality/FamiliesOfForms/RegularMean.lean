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
public import LeanK6.SphereIntegrality.FamiliesOfForms.MeanBranch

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}
namespace Data
variable {D : Data A}

def StrictAlong (D : Data A) (f : E → ℂ) (L : FormSpace E) (x : E) : Prop :=
  ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ y ∈ ball x r, y ∈ D.good → ∀ z ∈ ball x r, z ∈ D.good →
    ‖f y - f z - L (y-z)‖ ≤ ε * ‖y-z‖

theorem strictAlong_of_gradient {f : E → ℂ} {L : FormSpace E} {g : E → FormSpace E}
    (m : x ∈ D.U) (d : ∀ᶠ y in 𝓝 x, y ∈ D.good → HasFDerivAt f (g y) y)
    (a : ∀ ε > (0:ℝ), ∀ᶠ y in 𝓝 x, ‖g y - L‖ ≤ ε) :
    D.StrictAlong f L x := by
  intro ε h
  let C := ε/3
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨r,t,l⟩ := Metric.eventually_nhds_iff_ball.mp
    ((D.op.eventually_mem m).and (d.and (a C hc)))
  let k := fun y => f y - L y
  have bound {u v : E} (b : segment ℝ u v ⊆ {w ∈ ball x r | D.det w ≠ 0}) :
      ‖k v - k u‖ ≤ C * ‖v-u‖ := by
    apply (convex_segment u v).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun y => g y - L) _ _ (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    · intro y hy
      obtain ⟨j,n⟩ := b hy
      exact (((l y j).2.1 ⟨(l y j).1,n⟩).sub L.hasFDerivAt).hasFDerivWithinAt
    exact fun y hy => (l y (b hy).1).2.2
  refine ⟨r,t,fun y i j z b u => ?_⟩
  obtain ⟨q,w,v,e⟩ := detour isOpen_ball (convex_ball _ _) (fun y n => D.hol_det (l y n).1)
    b u.2 i j.2
  have p : ‖y-q‖ ≤ 2*‖y-z‖ := by
    rw [← dist_eq_norm,← dist_eq_norm] at w ⊢
    exact (dist_triangle_right y q z).trans (by linarith)
  rw [show f y - f z - L (y-z) = k y - k z by unfold k; rw [map_sub]; abel]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (k q) _).trans
  apply (add_le_add (bound e) (bound v)).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left p hc.le)
    (mul_le_mul_of_nonneg_left w hc.le)).trans_eq (by unfold C; ring)

namespace Cylinder
variable {Z : D.Cylinder p} [FiniteDimensional ℂ E]

theorem strict_mean (h : x ∈ ball p Z.δ) (i : A.ι x) :
    D.StrictAlong (A.mean x i Z.function) (A.ξ x i) x :=
  strictAlong_of_gradient (g := A.gradient x i) (base h)
    ((mean_deriv h).mono fun _ k b => k b i)
    (fun _ t => (gradient_near (D.sub (base h)) t).mono fun _ k => k i)

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
