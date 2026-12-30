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
public import LeanK6.SphereIntegrality.LocalDecompositions.Pieces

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
open Module Finset DirectSum HarmonicMaps
variable {K W ι κ : Type} [NormedField K] [IsUltrametricDist K] [AddCommGroup W]
  [Module K W] [Fintype ι] [Fintype κ] {n : ℕ}

section Values
variable (N : Bld K W n)
theorem mag_zero : N.val 0 = 0 := by
  obtain ⟨b,p,e⟩ := N.2
  rw [e,wnorm_zero]
theorem mag_pos {x : W} (h : x ≠ 0) : 0 < N.val x := by
  obtain ⟨b,p,e⟩ := N.2
  rw [e]
  exact wnorm_pos _ _ h
theorem mag_nonneg (x : W) : 0 ≤ N.val x := by
  obtain ⟨b,p,e⟩ := N.2
  rw [e]
  exact wnorm_nonneg _ _ _
theorem mag_le (x y : W) : N.val (x+y) ≤ max (N.val x) (N.val y) := by
  obtain ⟨b,p,e⟩ := N.2
  rw [e]
  exact wnorm_add_le _ _ _ _
theorem mag_add {x y : W} (h : N.val y < N.val x) : N.val (x+y) = N.val x := by
  obtain ⟨b,p,e⟩ := N.2
  rw [e] at h ⊢
  exact wnorm_add_eq _ _ h
theorem mag_sub {x y : W} (h : N.val (y-x) < N.val x) : N.val y = N.val x := by
  simpa using mag_add N h
theorem mag_neg (x : W) : N.val (-x) = N.val x := by
  obtain ⟨b,p,e⟩ := N.2
  rw [e,wnorm_neg]
theorem mag_smul (c : K) (x : W) : N.val (c • x) = ‖c‖ * N.val x := by
  obtain ⟨b,p,e⟩ := N.2
  rw [e,wnorm_smul]
omit [Fintype ι] in
theorem mag_sum {s : Finset ι} {f : ι → W} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, N.val (f i) ≤ c) : N.val (∑ i ∈ s, f i) ≤ c := by
  obtain ⟨b,p,e⟩ := N.2
  simp only [e] at h ⊢
  exact wnorm_sum_le _ _ s f hc h
omit [Fintype ι] in
theorem mag_sum_lt {s : Finset ι} {f : ι → W} {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, N.val (f i) < c) : N.val (∑ i ∈ s, f i) < c := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · rwa [sum_empty,mag_zero]
  obtain ⟨i,hi,m⟩ := exists_max_image s (fun i => N.val (f i)) ne
  exact (mag_sum N (mag_nonneg N _) m).trans_lt (h i hi)

def logN (N : Bld K W n) (u : W) : ℝ := Real.log (N.val u)

theorem logN_mono {u v : W} (hu : u ≠ 0) (h : N.val u ≤ N.val v) :
    logN N u ≤ logN N v := Real.log_le_log (mag_pos _ hu) h
end Values

namespace Pieces

def Ortho (D : Pieces K W ι) (N : Bld K W n) : Prop :=
  ∀ i u, N.val (D.atIndex i u) ≤ N.val u

def Shifts (D : Pieces K W ι) (N M : Bld K W n) (p : ι → ℝ) : Prop :=
  ∀ i u, u ∈ D.space i → M.val u = Real.exp (p i) * N.val u

variable {D : Pieces K W ι} {N M : Bld K W n} {u : W} {i : ι}

theorem Ortho.peak (h : D.Ortho N) (hu : u ≠ 0) : ∃ i, N.val (D.atIndex i u) = N.val u := by
  by_contra! e
  have t := mag_sum_lt N (s := univ) (f := fun i => D.atIndex i u)
    (mag_pos N hu) (fun i _ => (h i u).lt_of_ne (e i))
  rw [D.total] at t
  exact lt_irrefl _ t

theorem active_ne (hu : u ≠ 0) (e : N.val (D.atIndex i u) = N.val u) :
    D.atIndex i u ≠ 0 := fun z => by rw [z,mag_zero] at e; exact (mag_pos _ hu).ne e

theorem bound (D : Pieces K W ι) {u : W} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, N.val (D.atIndex i u) ≤ c) : N.val u ≤ c := by
  simpa only [D.total] using mag_sum N (s := univ) (f := fun i => D.atIndex i u) hc (fun i _ => h i)

theorem bound_lt (D : Pieces K W ι) {u : W} {c : ℝ} (hc : 0 < c)
    (h : ∀ i, N.val (D.atIndex i u) < c) : N.val u < c := by
  simpa only [D.total] using mag_sum_lt N (s := univ) (f := fun i => D.atIndex i u) hc (fun i _ => h i)

theorem Ortho.le_of_pieces (h : D.Ortho N)
    (e : ∀ i u, u ∈ D.space i → M.val u ≤ N.val u) (v : W) : M.val v ≤ N.val v :=
  D.bound (mag_nonneg _ _) fun i => (e _ _ (D.mem i _)).trans (h i _)

theorem Ortho.eq_of_pieces (h : D.Ortho N) (g : D.Ortho M)
    (e : ∀ i u, u ∈ D.space i → M.val u = N.val u) : M = N :=
  Subtype.ext (funext fun v => le_antisymm (h.le_of_pieces (fun i u h' => (e i u h').le) v)
    (g.le_of_pieces (fun i u h' => (e i u h').ge) v))

theorem Ortho.along [DecidableEq ι] (h : D.Ortho N) {k : ι → ℕ}
    (β : ∀ i, Basis (Fin (k i)) K (D.space i)) :
    Along D.internal k N := by
  apply (along_iff D.internal β N).mpr
  intro v i
  have t := h i (∑ j, (v j : W))
  rw [D.project_sum (u := fun j => (v j : W)) (fun j => (v j).property)] at t
  exact t

theorem ortho_of_along [DecidableEq ι] {k : ι → ℕ} {V : ι → Submodule K W}
    {g : IsInternal V} (β : ∀ i, Basis (Fin (k i)) K (V i)) (h : Along g k N) :
    (ofInternal g).Ortho N := by
  intro i u
  let v := fun j => (⟨(ofInternal g).atIndex j u,take_mem g j u⟩ : V j)
  have b := (along_iff g β N).mp h v i
  change N.val _ ≤ N.val (∑ j, (ofInternal g).atIndex j u) at b
  rwa [(ofInternal g).total] at b

end Pieces

end Tilt
end SphereIntegrality
end
