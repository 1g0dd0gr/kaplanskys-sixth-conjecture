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

public import LeanK6.LinkInvariants.Framing.Rounding
public import LeanK6.LinkInvariants.SmoothApproximation.Ribbon
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Framing

open LeanK6.Divisibility.LinkApprox Function Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}

theorem periodic_derivative (hf : Periodic f 1) : Periodic (deriv f) 1 := by
  intro t
  have he : (fun s => f (s + 1)) = f := funext hf
  rw [← deriv_comp_add_const f 1 t, he]

theorem velocity_slope {m : ℕ} [NeZero m] (v : Fin m → E) (k : ℤ) :
    velocity v (vertexIndex m k) = slope (polygonFin v) (grid m k) (grid m (k + 1)) := by
  rw [slope_def_module, polygonFin, polygon_grid _ (NeZero.pos m),
    polygon_grid _ (NeZero.pos m), grid_succ, add_sub_cancel_left, one_div, inv_inv]
  simp only [velocity, edgeVector, repeatVertices, index_succ]

section Limits

variable {α : Type*} {l : Filter α} {n : α → ℕ} [∀ i, NeZero (n i)]
  {v : ∀ i, Fin (n i) → E} {t : α → ℝ} {k : α → ℤ} {x : ℝ}

theorem tendsto_velocity (hf : ContDiff ℝ 1 f) (hp : Periodic f 1) (hn : Tendsto n l atTop)
    (hv : ∀ i, NearbyFin f (v i)) (hk : Tendsto (fun i => grid (n i) (k i)) l (𝓝 x)) :
    Tendsto (fun i => velocity (v i) (vertexIndex (n i) (k i))) l (𝓝 (deriv f x)) := by
  have ht : Tendsto (fun i => grid (n i) (k i + 1)) l (𝓝 x) := by
    simpa only [grid_succ, add_zero] using hk.add (tendsto_mesh hn)
  have hne (i : α) : grid (n i) (k i) ≠ grid (n i) (k i + 1) := by
    have hi : 0 < (n i : ℝ) := by exact_mod_cast NeZero.pos (n i)
    rw [grid_succ]
    exact (lt_add_of_pos_right _ (by positivity)).ne
  have h := tendsto_deformTo_slope hf hn
    (Eventually.of_forall fun i => (hv i).nearby hp)
    (u := fun _ => 1) (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩)
    hk ht (Eventually.of_forall hne)
  simpa only [velocity_slope, polygonFin, deformTo_one] using h

theorem tendsto_roundedDirection (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hn : Tendsto n l atTop) (hv : ∀ i, NearbyFin f (v i)) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => roundedDirection (v i) (t i)) l (𝓝 (deriv f x)) := by
  have hk := tendsto_grid_cell hn ht
  have hk' : Tendsto (fun i => grid (n i) (cell (n i) (t i) - 1)) l (𝓝 x) := by
    have he (m : ℕ) (k : ℤ) : grid m (k - 1) = grid m k - 1 / (m : ℝ) := by
      rw [eq_sub_iff_add_eq, ← grid_succ, sub_add_cancel]
    simpa only [he, sub_zero] using hk.sub (tendsto_mesh hn)
  simp only [roundedDirection_cell]
  exact tendsto_blend (tendsto_velocity hf hp hn hv hk') (tendsto_velocity hf hp hn hv hk)
    (u := fun i => cornerTime (Int.fract (n i * t i)))
    (Eventually.of_forall fun _ => cornerTime_maps
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

theorem tendsto_roundedField (hf : ContinuousAt f x) (hp : Periodic f 1)
    (hn : Tendsto n l atTop) (hv : ∀ i, NearbyFin f (v i)) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => roundedField (v i) (t i)) l (𝓝 (f x)) := by
  have h := Eventually.of_forall (f := l) fun i => (hv i).nearby hp
  exact tendsto_blend (tendsto_vertex hf hn h (tendsto_grid_cell hn ht))
    (tendsto_vertex hf hn h (tendsto_grid_succ_cell hn ht))
    (u := fun i => edgeTime (Int.fract (n i * t i)))
    (Eventually.of_forall fun _ => edgeTime_maps
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

end Limits

def linearPath (d v : ℝ → E) (u : unitInterval) (t : ℝ) := blend (d t) (v t) u.val

theorem continuous_linearPath (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry (linearPath f g)) := by
  unfold uncurry linearPath blend
  fun_prop

theorem periodic_linearPath (hf : Periodic f 1) (hg : Periodic g 1) (u : unitInterval) :
    Periodic (linearPath f g u) 1 := by
  intro t
  rw [linearPath, hf, hg, linearPath]

@[simp] theorem linearPath_zero (f g : ℝ → E) : linearPath f g 0 = f := by
  funext t
  simp [linearPath]

@[simp] theorem linearPath_one (f g : ℝ → E) : linearPath f g 1 = g := by
  funext t
  simp [linearPath]

theorem eventually_rounded_pair (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hg : Continuous g) (hq : Periodic g 1) {P : E → E → Prop}
    (hP : ∀ x, ∀ᶠ y : E × E in 𝓝 (deriv f x, g x), P y.1 y.2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : Fin n → E, NearbyFin f v → NearbyFin g w →
      ∀ u a : unitInterval, ∀ t, P (linearPath (deriv f) (roundedDirection v) u t)
        (linearPath g (roundedField w) a t) := by
  by_contra hbad
  obtain ⟨n, hn, hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hbad)
  simp only [not_forall] at hb
  choose inst v w hv hw u a t ht using hb
  have hb' (m : ℕ) :
      ¬ P (linearPath (deriv f) (roundedDirection (v m)) (u m) (Int.fract (t m)))
        (linearPath g (roundedField (w m)) (a m) (Int.fract (t m))) := by
    rw [periodic_fract (periodic_linearPath (periodic_derivative hp)
      (periodic_roundedDirection _) _), periodic_fract (periodic_linearPath hq
        (periodic_roundedField _) _)]
    exact ht m
  obtain ⟨x, _, φ, hφ, hx⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      (x := fun m => Int.fract (t m))
      (fun m => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hn' := hn.comp hφ.tendsto_atTop
  let _ : ∀ i, NeZero ((n ∘ φ) i) := fun i => inst (φ i)
  have hl := tendsto_roundedDirection hf hp hn' (fun m => hv (φ m)) hx
  have hr := tendsto_roundedField hg.continuousAt hq hn' (fun m => hw (φ m)) hx
  have hl' := tendsto_blend (((hf.continuous_deriv le_rfl).tendsto x).comp hx) hl
    (u := fun m => (u (φ m)).val) (Eventually.of_forall fun m => (u (φ m)).property)
  have hr' := tendsto_blend ((hg.tendsto x).comp hx) hr
    (u := fun m => (a (φ m)).val) (Eventually.of_forall fun m => (a (φ m)).property)
  obtain ⟨m, hm⟩ := ((hl'.prodMk_nhds hr').eventually (hP x)).exists
  exact hb' (φ m) hm

theorem eventually_rounded_transverse (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hg : Continuous g) (hq : Periodic g 1)
    (hi : ∀ t, LinearIndependent ℝ ![deriv f t, g t]) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : Fin n → E, NearbyFin f v → NearbyFin g w →
      ∀ u a : unitInterval, ∀ t, LinearIndependent ℝ
        ![linearPath (deriv f) (roundedDirection v) u t, linearPath g (roundedField w) a t] := by
  apply eventually_rounded_pair hf hp hg hq (P := fun d z => LinearIndependent ℝ ![d, z])
  exact fun x => transverse_eventually (hi x) (continuous_fst.tendsto _) (continuous_snd.tendsto _)

end LeanK6.Divisibility.Framing
