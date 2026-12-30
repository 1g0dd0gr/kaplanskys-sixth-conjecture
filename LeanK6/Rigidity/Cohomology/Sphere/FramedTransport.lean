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

public import LeanK6.Rigidity.Cohomology.Sphere.FramedUniform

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

open Local

variable {m : ℕ} {S : Type*} [MetricSpace S]

namespace Local

theorem ratio_bound [CompactSpace S] (v : C(S,Ordered m)) :
    ∃ B : ℝ, 0 < B ∧
      ∀ s t i, ‖tangent (v t) i / tangent (v s) i‖ ≤ B := by
  let f : C((S × S) × Fin m,ℂ) :=
    ⟨fun q => tangent (v q.1.2) q.2 / tangent (v q.1.1) q.2,
      continuous_prod_of_discrete_right.mpr fun i =>
        (((continuous_tangent i).comp v.continuous).comp continuous_snd).div
          (((continuous_tangent i).comp v.continuous).comp continuous_fst)
          (fun _ => tangent_ne _ i)⟩
  exact ⟨‖f‖+1,by positivity,fun s t i =>
    (f.norm_coe_le_norm ((s,t),i)).trans (le_add_of_nonneg_right zero_le_one)⟩

variable (v : C(S × I,Ordered m)) (r : ℝ) (n : ℕ)

def stage (j : ℕ) (u : S × I) := v (u.1,u.2 * cut n j)

theorem continuous_stage (j : ℕ) : Continuous (stage v n j) :=
  v.continuous.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))

def walk : ℕ → S × I → ℂ → ℂ
  | 0 => fun _ => id
  | j+1 => fun u z => step r (stage v n j u) (stage v n (j+1) u) (walk j u z)

theorem walk_succ (j : ℕ) (u : S × I) (z : ℂ) :
    walk v r n (j+1) u z =
      step r (stage v n j u) (stage v n (j+1) u) (walk v r n j u z) := rfl

theorem continuous_walk (j : ℕ) :
    Continuous fun q : (S × I) × ℂ => walk v r n j q.1 q.2 := by
  induction j with
  | zero => exact continuous_snd
  | succ j ih =>
    exact (continuous_step r).comp (((continuous_stage v n j).comp continuous_fst).prodMk
      (((continuous_stage v n (j+1)).comp continuous_fst).prodMk ih))

theorem walk_static (j : ℕ) (u : S × I)
    (h : ∀ i, stage v n i u = stage v n 0 u) (z : ℂ) :
    walk v r n j u z = z := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk_succ,h j,h (j+1),step_self,ih]

theorem walk_zero (j : ℕ) (s : S) (z : ℂ) : walk v r n j (s,0) z = z := by
  apply walk_static
  simp [stage]

theorem walk_fixed (hr : 0 < r) {R : ℝ} (h : ∀ u i, ‖center (v u) i‖ ≤ R)
    (j : ℕ) (u : S × I) {z : ℂ} (hz : R + 2*r ≤ ‖z‖) :
    walk v r n j u z = z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk_succ,ih]
    exact step_fixed hr (h _) _ hz

theorem walk_far (hr : 0 < r) (hr' : r ≤ 1/4)
    (j : ℕ) (u : S × I) {z : ℂ}
    (hz : ∀ t i, 1/2 ≤ ‖z - center (v (u.1,t)) i‖) : walk v r n j u z = z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk_succ,ih,step,shift,Finset.sum_eq_zero,add_zero]
    exact fun i _ => move_outer hr _ i
      ((show 2*r ≤ 1/2 by linarith).trans (hz _ i))

theorem walk_bijective
    (h : ∀ s t, dist s t ≤ 1 / ((n : ℝ)+1) →
      cost r (v s) (v t) < 1)
    {j : ℕ} (hj : j ≤ n+1) (u : S × I) : Function.Bijective (walk v r n j u) := by
  induction j with
  | zero => exact Function.bijective_id
  | succ j ih =>
    have h1 : dist (u.1,u.2 * cut n j) (u.1,u.2 * cut n (j+1)) ≤ 1 / ((n : ℝ)+1) := by
      rw [Prod.dist_eq,dist_self]
      exact max_le (by positivity) (cut_dist n j (by omega) u.2)
    exact (step_bijective (h _ _ h1)).comp
      (ih (by omega))

theorem walk_regular
    (h : ∀ s t, dist s t ≤ 1 / ((n : ℝ)+1) →
      cost r (v s) (v t) < 1)
    {j : ℕ} (hj : j ≤ n+1) (u : S × I) : PlaneRegular (walk v r n j u) := by
  induction j with
  | zero => exact PlaneRegular.id_regular
  | succ j ih =>
    have h1 : dist (u.1,u.2 * cut n j) (u.1,u.2 * cut n (j+1)) ≤ 1 / ((n : ℝ)+1) := by
      rw [Prod.dist_eq,dist_self]
      exact max_le (by positivity) (cut_dist n j (by omega) u.2)
    exact (step_regular (h _ _ h1)).comp
      (ih (by omega))

theorem walk_germ (hr : 0 < r) (hs : ∀ s, Separate r (v s))
    {B : ℝ} (hB : 0 < B) (hc : ∀ s t i, ‖tangent (v t) i / tangent (v s) i‖ ≤ B)
    (j : ℕ) (u : S × I) (i : Fin m) {z : ℂ}
    (hz : ‖z - center (v (u.1,0)) i‖ ≤ r / B) :
    walk v r n j u z = germ (v (u.1,0)) (stage v n j u) i z := by
  induction j with
  | zero =>
    rw [walk,stage,cut_start,mul_zero,germ_refl]
    rfl
  | succ j ih =>
    have sep : Separate r (stage v n j u) := hs _
    rw [walk_succ,ih,step_germ hr sep _ i,germ_comp]
    rw [germ,add_sub_cancel_left,norm_mul]
    exact (mul_le_mul (hc _ _ i) hz (norm_nonneg _) hB.le).trans_eq
      (mul_div_cancel₀ _ hB.ne')

end Local

structure Transport (v : C(S × I,Ordered m)) where
  move : S × I → ℂ → ℂ
  continuous : Continuous fun q : (S × I) × ℂ => move q.1 q.2
  bijective : ∀ u, Function.Bijective (move u)
  regular : ∀ u, PlaneRegular (move u)
  start : ∀ s z, move (s,0) z = z
  static : ∀ s, (∀ t, v (s,t) = v (s,0)) → ∀ t z, move (s,t) z = z
  far : ∀ u z, (∀ t i, 1/2 ≤ ‖z - center (v (u.1,t)) i‖) → move u z = z
  support : ∃ R : ℝ, 0 < R ∧ (∀ u i, ‖center (v u) i‖ < R) ∧
    ∀ u z, R ≤ ‖z‖ → move u z = z
  affine : ∃ ρ : ℝ, 0 < ρ ∧ ∀ u i z, ‖z - center (v (u.1,0)) i‖ ≤ ρ →
    move u z = germ (v (u.1,0)) (v u) i z

theorem transport [CompactSpace S] (v : C(S × I,Ordered m)) : Nonempty (Transport v) := by
  obtain ⟨r₀,hr₀,hs₀⟩ := separation v
  let r := min r₀ (1/4)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hs : ∀ s, Separate r (v s) := fun s i j h =>
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (hs₀ s i j h)
  obtain ⟨R,hR,hb⟩ := radius v
  obtain ⟨B,hB,hc⟩ := ratio_bound v
  obtain ⟨δ,hδ,hd⟩ := uniform_cost v r
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨walk v r n (n+1),continuous_walk _ _ _ _,
    walk_bijective v r n (fun s t h => hd _ _ (h.trans_lt hn)) le_rfl,
    walk_regular v r n (fun s t h => hd _ _ (h.trans_lt hn)) le_rfl,
    walk_zero _ _ _ _,?_,fun u _ => walk_far v r n hr (min_le_right _ _) _ u,
    ⟨R+2*r,by positivity,?_,fun u _ => walk_fixed v r n hr hb _ u⟩,
    ⟨r/B,by positivity,?_⟩⟩
  · intro s he t z
    apply walk_static
    intro i
    exact (he _).trans (he _).symm
  · exact fun u i => (hb u i).trans_lt (lt_add_of_pos_right _ (by positivity))
  · intro u i z hz
    rw [walk_germ v r n hr hs hB hc _ u i hz,stage,cut_end,mul_one]

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
