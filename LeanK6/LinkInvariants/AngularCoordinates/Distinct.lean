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

public import LeanK6.LinkInvariants.AngularCoordinates.Clock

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

theorem range_angle (A : Leg m) (a : s ∈ core) : angle A s ∈ Ioo (-(1/4)) (3/4) := by
  cases A <;> rw [angle] <;> constructor <;> linarith [a.1,a.2]

theorem angle_unique (h : s ∈ core) (k : t ∈ core) (q : ℤ)
    (e : angle A s = angle B t + q) : q = 0 := by
  have u := range_angle A h
  have v := range_angle B k
  have a : -(1 : ℝ) < q := by linarith [u.1,v.2]
  have d : (q : ℝ) < 1 := by linarith [v.1,u.2]
  have x : -1 < q := by exact_mod_cast a
  have y : q < 1 := by exact_mod_cast d
  omega

theorem entry_unique (h : s ∈ core) (k : t ∈ core) (x : entry g A = entry g B)
    (e : angle A s = angle B t) : A = B := by
  cases A <;> cases B <;> simp only [angle,entry] at x e
  · exact congrArg rise x
  · linarith [h.2,k.2]
  · linarith [h.2,k.2]
  · exact congrArg fall (g.symm.injective x)

theorem distinct_paths (b : Travel g) (u : Embedded f) (h : s ∈ core) (k : t ∈ core)
    (p : paths f A s = paths f B t) : A = B := by
  have w := paths_substitute u (periodic_orbit b 1) p
  rw [paths_orbit,paths_orbit,wave_inj one_pos,revolve_eq_iff] at w
  obtain ⟨q,v,j⟩ := w
  have a := angle_unique h k _ v
  subst q
  simp only [zpow_zero,Equiv.Perm.one_apply,Int.cast_zero,add_zero] at v j
  exact entry_unique h k j v

theorem continuous_paths (p : ∀ c, Continuous (f c)) (A : Leg m) : Continuous (paths f A) := by
  apply (p _).comp (f := clock g A)
  unfold clock
  cases A <;> simp only [angle] <;> fun_prop

end LeanK6.Divisibility.Angular
end

