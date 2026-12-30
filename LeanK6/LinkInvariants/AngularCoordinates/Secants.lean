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

public import LeanK6.LinkInvariants.AngularCoordinates.Tips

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

def pace (g : Equiv.Perm (Fin m)) (A : Leg m) : ℝ :=
  (match A with | rise _ => 1 | fall _ => -1) / (turns (part g A) : ℝ)

theorem difference (g : Equiv.Perm (Fin m)) (A : Leg m) (s t : ℝ) :
    clock g A t - clock g A s = pace g A * (t-s) := by
  cases A <;> simp only [clock,pace,angle] <;> ring

theorem derivative_clock (g : Equiv.Perm (Fin m)) (A : Leg m) (s : ℝ) :
    HasDerivAt (clock g A) (pace g A) s := by
  have m : clock g A = fun t => pace g A * (t-s) + clock g A s :=
    funext fun t => sub_eq_iff_eq_add.mp (difference g A s t)
  have p := (((hasDerivAt_id' s).sub_const s).const_mul (pace g A)).add_const (clock g A s)
  rw [mul_one] at p
  exact m.symm ▸ p

theorem derivative_path (h : ∀ c, ContDiff ℝ 1 (f c)) (A : Leg m) (s : ℝ) :
    deriv (paths f A) s = pace g A • deriv (f (part g A)) (clock g A s) :=
  (((h (part g A)).differentiable one_ne_zero _).hasDerivAt.scomp s (derivative_clock g A s)).deriv

theorem slope_paths (f : Component g → ℝ → E3) (A : Leg m) (s t : ℝ) :
    slope (paths f A) s t = pace g A • slope (f (part g A)) (clock g A s) (clock g A t) := by
  rw [slope_def_module]
  change (t-s)⁻¹ • (f (part g A) (clock g A t) - f (part g A) (clock g A s)) = _
  have p := sub_smul_slope (f (part g A)) (clock g A s) (clock g A t)
  rw [vsub_eq_sub] at p
  rw [← p,difference,smul_smul]
  rcases eq_or_ne s t with rfl|u
  · simp
  rw [show (t-s)⁻¹ * (pace g A * (t-s)) = pace g A by
    rw [mul_comm (pace g A),inv_mul_cancel_left₀ (sub_ne_zero.mpr u.symm)]]

variable {N : I → ℕ} [∀ i, NeZero (N i)]
    {v : ∀ i, Component g → Fin (N i) → E3}

theorem tends_slope (p : ∀ c, Periodic (f c) 1) (d : ∀ c, ContDiff ℝ 1 (f c))
    (n : Tendsto N l atTop) (a : ∀ᶠ i in l, ∀ c, NearbyFin (f c) (v i c))
    {S T : I → ℝ} (s₀ : Tendsto S l (𝓝 t)) (s₁ : Tendsto T l (𝓝 t))
    (ne : ∀ᶠ i in l, S i < T i) (A : Leg m) :
    Tendsto (fun i => slope (shape (v i) A) (S i) (T i)) l (𝓝 (deriv (paths f A) t)) := by
  have g₀ := (clock_cont g A).tendsto t
  have u : ∀ᶠ i in l, clock g A (S i) ≠ clock g A (T i) := by
    filter_upwards [ne] with i hi
    cases A
    · exact (rise_clock _ _ hi).ne
    · exact (fall_clock _ _ hi).ne.symm
  have v₀ := tendsto_deformTo_slope (d (part g A)) n
    (v := fun i => repeatVertices (v i (part g A)))
    (a.mono fun i hi => (hi _).nearby (p _))
    (u := fun _ => 1) (Eventually.of_forall fun _ => by norm_num)
    (g₀.comp s₀) (g₀.comp s₁) u
  simp only [deformTo_one,comp_apply] at v₀
  simp only [shape,slope_paths,derivative_path d]
  exact tendsto_const_nhds.smul v₀

end LeanK6.Divisibility.Angular
end

