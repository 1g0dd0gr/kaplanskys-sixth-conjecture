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

public import LeanK6.LinkInvariants.AngularCoordinates.Spacing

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

section
variable {a d : ℤ} {w : ℤ → E3} {q : Probe}

theorem grid_strict (hn : 0 < n) : StrictMono (grid n) :=
  fun _ _ p => div_lt_div_of_pos_right (Int.cast_lt.mpr p) (Nat.cast_pos.mpr hn)

theorem polygon_grows (hn : 0 < n) (h : q (w a) < q (w (a+1))) :
    StrictMonoOn (q ∘ polygon w n) (Icc (grid n a) (grid n (a+1))) := by
  intro x hx y hy hxy
  rw [comp_apply, comp_apply,polygon_eq w hn hx,polygon_eq w hn hy,test_blend,test_blend]
  have k := mul_lt_mul_of_pos_left hxy (Nat.cast_pos (α := ℝ) |>.mpr hn)
  linarith only [mul_pos (sub_pos.mpr k) (sub_pos.mpr h)]

theorem polygon_increasing (hn : 0 < n) (ad : a ≤ d)
    (h : ∀ r, a ≤ r → r < d → q (w r) < q (w (r+1))) :
    StrictMonoOn (q ∘ polygon w n) (Icc (grid n a) (grid n d)) := by
  obtain ⟨t,rfl⟩ := Int.le.dest ad
  induction t with
  | zero =>
    intro x hx y hy e
    simp only [Nat.cast_zero,add_zero, Icc_self, mem_singleton_iff] at hx hy
    exact (e.ne (hx.trans hy.symm)).elim
  | succ t ih =>
    rw [Nat.cast_succ,← add_assoc] at h ⊢
    exact join_mono (ih (by omega) (fun r l p => h r l (by omega)))
      (polygon_grows hn (h _ (by omega) (by omega)))

end

def Preserves (f : ℝ → E3) (v : Fin n → E3) : Prop :=
  ∀ i j, samplesFin f n i 1 < samplesFin f n j 1 → v i 1 < v j 1

variable [NeZero n]

theorem Preserves.lift {F : ℝ → E3} {v : Fin n → E3} (p : Preserves F v)
    (e : Periodic F 1) (a d : ℤ) (l : F (grid n a) 1 < F (grid n d) 1) :
    repeatVertices v a 1 < repeatVertices v d 1 := by
  apply p
  change repeatVertices (samplesFin F n) a 1 < repeatVertices (samplesFin F n) d 1
  rw [repeat_samplesFin e]
  exact l

theorem Preserves.mono {F : ℝ → E3} {v : Fin n → E3} (p : Preserves F v)
    (e : Periodic F 1) {a d : ℤ} (l : grid n a < grid n d)
    (h : StrictMonoOn (fun t => F t 1) (Icc (grid n a) (grid n d))) :
    StrictMonoOn (fun t => polygonFin v t 1) (Icc (grid n a) (grid n d)) := by
  have g := grid_strict (NeZero.pos n)
  apply polygon_increasing (q := EuclideanSpace.proj (𝕜 := ℝ) 1) (w := repeatVertices v)
    (NeZero.pos n) (g.lt_iff_lt.mp l).le
  intro r u w
  exact p.lift e _ _ (h ⟨g.monotone u,g.monotone w.le⟩
    ⟨g.monotone (by omega),g.monotone (by omega)⟩ (g (by omega)))

theorem Preserves.anti {F : ℝ → E3} {v : Fin n → E3} (p : Preserves F v)
    (e : Periodic F 1) {a d : ℤ} (l : grid n a < grid n d)
    (h : StrictAntiOn (fun t => F t 1) (Icc (grid n a) (grid n d))) :
    StrictAntiOn (fun t => polygonFin v t 1) (Icc (grid n a) (grid n d)) := by
  have g := grid_strict (NeZero.pos n)
  have w : StrictMonoOn ((-(EuclideanSpace.proj (𝕜 := ℝ) 1 : Probe)) ∘ polygonFin v)
      (Icc (grid n a) (grid n d)) := by
    apply polygon_increasing (NeZero.pos n) (g.lt_iff_lt.mp l).le
    intro r u w
    exact neg_lt_neg (p.lift e _ _ (h ⟨g.monotone u,g.monotone w.le⟩
      ⟨g.monotone (by omega),g.monotone (by omega)⟩ (g (by omega))))
  exact fun _ s _ t d => neg_lt_neg_iff.mp (w s t d)

end LeanK6.Divisibility.Angular
end

