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

public import LeanK6.Rigidity.Cohomology.Sphere.FramedShift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

namespace Local

variable {m : ℕ}

section Uniform
variable {S : Type*} [MetricSpace S] [CompactSpace S] (v : C(S,Ordered m))

theorem separation : ∃ r : ℝ, 0 < r ∧ ∀ s, Separate r (v s) := by
  let D := {p : Fin m × Fin m // p.1 ≠ p.2}
  let f (q : S × D) := ‖center (v q.1) q.2.val.1 - center (v q.1) q.2.val.2‖
  have fc : Continuous f := continuous_prod_of_discrete_right.mpr fun e =>
    (((continuous_center e.val.1).comp v.continuous).sub
      ((continuous_center e.val.2).comp v.continuous)).norm
  by_cases hn : Nonempty (S × D)
  · obtain ⟨w,_,h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty fc.continuousOn
    have pos : 0 < f w := norm_pos_iff.mpr (sub_ne_zero.mpr
      (Function.Injective.ne (v w.1).1.property w.2.property))
    refine ⟨f w / 3,by positivity,fun s i j hij => ?_⟩
    calc
      3 * (f w / 3) = f w := by ring
      _ ≤ _ := h (Set.mem_univ (s,⟨(i,j),hij⟩))
  · exact ⟨1,one_pos,fun s i j hij => False.elim (hn ⟨s,⟨(i,j),hij⟩⟩)⟩

theorem radius : ∃ R : ℝ, 0 < R ∧ ∀ s i, ‖center (v s) i‖ ≤ R := by
  let c : C(S × Fin m,ℂ) := ⟨fun q => center (v q.1) q.2,
    continuous_prod_of_discrete_right.mpr fun i => (continuous_center i).comp v.continuous⟩
  exact ⟨‖c‖+1,by positivity,fun s i =>
    (c.norm_coe_le_norm (s,i)).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem uniform_cost (r : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : S, dist s t < δ → cost r (v s) (v t) < 1 := by
  let f (w : S × S) := cost r (v w.1) (v w.2)
  have fc : Continuous f := (continuous_cost r).comp
    ((v.continuous.comp continuous_fst).prodMk (v.continuous.comp continuous_snd))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous fc) _ one_pos
  refine ⟨δ,hδ,fun s t hst => ?_⟩
  have k := h (a := (s,t)) (b := (s,s))
    (by rw [Prod.dist_eq,dist_self,dist_comm t s]; exact max_lt hδ hst)
  change dist (cost r (v s) (v t)) (cost r (v s) (v s)) < 1 at k
  rw [cost_self,Real.dist_eq,sub_zero] at k
  exact (le_abs_self _).trans_lt k

end Uniform

def cut (n j : ℕ) : unitInterval :=
  ⟨min ((j : ℝ) / (n + 1)) 1,le_min (by positivity) zero_le_one,min_le_right _ _⟩

theorem cut_value {n j : ℕ} (h : j ≤ n+1) :
    (cut n j).val = (j : ℝ) / (n + 1) :=
  min_eq_left ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by exact_mod_cast h))

theorem cut_start (n : ℕ) : cut n 0 = 0 :=
  Subtype.ext (by simp [cut])

theorem cut_end (n : ℕ) : cut n (n+1) = 1 := by
  apply Subtype.ext
  rw [cut_value le_rfl,Nat.cast_add,Nat.cast_one,div_self (by positivity)]
  rfl

theorem cut_dist (n j : ℕ) (hj : j ≤ n) (t : unitInterval) :
    dist (t * cut n j) (t * cut n (j+1)) ≤ 1 / ((n : ℝ)+1) := by
  change dist (t.val * (cut n j).val) (t.val * (cut n (j+1)).val) ≤ _
  rw [dist_comm,Real.dist_eq,cut_value (Nat.succ_le_succ hj),cut_value (Nat.le_succ_of_le hj),
    Nat.cast_succ]
  have eq : t.val * ((j+1) / ((n : ℝ)+1)) - t.val * (j / ((n : ℝ)+1)) =
      t.val / ((n : ℝ)+1) := by ring
  rw [eq,abs_of_nonneg (div_nonneg t.property.1 (by positivity))]
  exact div_le_div_of_nonneg_right t.property.2 (by positivity)

end Local

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
