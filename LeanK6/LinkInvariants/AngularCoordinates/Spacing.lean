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

public import LeanK6.LinkInvariants.AngularCoordinates.Distinct

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Angular
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg Radial SweepRead Spatial
open scoped Classical ContDiff
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {A B : Leg m}
    {f h : Component g → ℝ → E3} {c : Component g}

def factor (g : Equiv.Perm (Fin m)) := ∏ i, 4 * turns (component g i)

def size (g : Equiv.Perm (Fin m)) (k : ℕ) := factor g * (k+1)

theorem factor_pos (g : Equiv.Perm (Fin m)) : 0 < factor g :=
  Finset.prod_pos fun i _ => Nat.mul_pos (by decide) (turns_pos _)

instance (g : Equiv.Perm (Fin m)) (k : ℕ) : NeZero (size g k) :=
  ⟨(Nat.mul_pos (factor_pos g) (Nat.succ_pos k)).ne'⟩

theorem size_bound (g : Equiv.Perm (Fin m)) (k : ℕ) : k+1 ≤ size g k :=
  Nat.le_mul_of_pos_left _ (factor_pos g)

theorem size_grows (g : Equiv.Perm (Fin m)) : Tendsto (size g) atTop atTop :=
  tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (size_bound g k)) tendsto_id

def Aligned (g : Equiv.Perm (Fin m)) (n : ℕ) := ∀ c : Component g, 4 * turns c ∣ n

theorem aligned_size (g : Equiv.Perm (Fin m)) (k : ℕ) : Aligned g (size g k) := by
  intro c
  have u : 4 * turns (component g c.out) ∣ factor g :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ c.out)
  rw [component_out] at u
  exact dvd_mul_of_dvd_left u _

theorem aligned_clock [NeZero n] (h : Aligned g n) (A : Leg m)
    (v : ∃ k : ℤ, 4 * angle A s = k) : ∃ j, clock g A s = grid n j := by
  obtain ⟨k,hk⟩ := v
  obtain ⟨r,hr⟩ := h (part g A)
  refine ⟨(k + 4*slot g (entry g A)) * r,?_⟩
  have t := turns_pos (part g A)
  have t' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [clock,grid,div_eq_div_iff (by positivity) t',hr]
  push_cast
  rw [← hk]
  ring

theorem aligned_bottom [NeZero n] (h : Aligned g n) (A : Leg m) :
    ∃ j, clock g A (-(1/4)) = grid n j := by
  apply aligned_clock h
  cases A with
  | rise => exact ⟨-1,by norm_num [angle]⟩
  | fall => exact ⟨3,by norm_num [angle]⟩

theorem aligned_top [NeZero n] (h : Aligned g n) (A : Leg m) :
    ∃ j, clock g A (1/4) = grid n j := by
  apply aligned_clock h
  cases A <;> exact ⟨1,by norm_num [angle]⟩

theorem rise_clock (g : Equiv.Perm (Fin m)) (i : Fin m) : StrictMono (clock g (rise i)) := by
  intro s t p
  exact div_lt_div_of_pos_right (add_lt_add_left p _) (Nat.cast_pos.mpr (turns_pos (part g _)))

theorem fall_clock (g : Equiv.Perm (Fin m)) (i : Fin m) : StrictAnti (clock g (fall i)) := by
  intro s t p
  exact div_lt_div_of_pos_right (add_lt_add_left (sub_lt_sub_left p (1/2)) _)
    (Nat.cast_pos.mpr (turns_pos (part g _)))

theorem clock_cont (g : Equiv.Perm (Fin m)) (A : Leg m) : Continuous (clock g A) := by
  unfold clock
  cases A <;> simp only [angle] <;> fun_prop

end LeanK6.Divisibility.Angular
end

