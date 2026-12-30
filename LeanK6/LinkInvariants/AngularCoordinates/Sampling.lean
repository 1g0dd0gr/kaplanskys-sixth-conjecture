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

public import LeanK6.LinkInvariants.AngularCoordinates.Increasing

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

variable [NeZero n] {v : Component g → Fin n → E3}

def shape (v : Component g → Fin n → E3) := paths (fun c => polygonFin (v c))

theorem climb_clock (h : Rising (paths f)) (i : Fin m) :
    StrictMonoOn (fun t => f (part g (rise i)) t 1)
      (Icc (clock g (rise i) (-(1/4))) (clock g (rise i) (1/4))) := by
  have u := intermediate_value_Icc (show (-(1/4) : ℝ) ≤ 1/4 by norm_num)
    (clock_cont g (rise i)).continuousOn
  intro x hx y hy e
  obtain ⟨s,hs,rfl⟩ := u hx
  obtain ⟨t,ht,rfl⟩ := u hy
  exact h.mono (rise i) hs ht ((rise_clock g i).lt_iff_lt.mp e)

theorem descend_clock (h : Rising (paths f)) (i : Fin m) :
    StrictAntiOn (fun t => f (part g (fall i)) t 1)
      (Icc (clock g (fall i) (1/4)) (clock g (fall i) (-(1/4)))) := by
  have u := intermediate_value_Icc' (show (-(1/4) : ℝ) ≤ 1/4 by norm_num)
    (clock_cont g (fall i)).continuousOn
  intro x hx y hy e
  obtain ⟨s,hs,rfl⟩ := u hx
  obtain ⟨t,ht,rfl⟩ := u hy
  exact h.mono (fall i) ht hs ((fall_clock g i).lt_iff_gt.mp e)

theorem shape_rising (h : Rising (paths f)) (j : ∀ c, Periodic (f c) 1)
    (a : Aligned g n) (w : ∀ c, Preserves (f c) (v c)) : Rising (shape v) := by
  refine ⟨continuous_paths (fun c => continuous_polygonFin (v c)),?_⟩
  intro A
  obtain ⟨u,p⟩ := aligned_bottom a A
  obtain ⟨z,q⟩ := aligned_top a A
  cases A with
  | rise i =>
    have k := climb_clock h i
    have l := rise_clock g i (show (-(1/4) : ℝ) < 1/4 by norm_num)
    rw [p,q] at k l
    apply ((w _).mono (j _) l k).comp ((rise_clock g i).strictMonoOn band)
    rw [← p,← q]
    exact fun _ h => ⟨(rise_clock g i).monotone h.1,(rise_clock g i).monotone h.2⟩
  | fall i =>
    have k := descend_clock h i
    have l := fall_clock g i (show (-(1/4) : ℝ) < 1/4 by norm_num)
    rw [p,q] at k l
    apply ((w _).anti (j _) l k).comp ((fall_clock g i).strictAntiOn band)
    rw [← p,← q]
    exact fun _ h => ⟨(fall_clock g i).antitone h.2,(fall_clock g i).antitone h.1⟩

theorem shape_node (v : Component g → Fin n → E3) (A : Leg m) {z : ℤ} (q : clock g A s = grid n z) :
    shape v A s = node v (part g A,vertexIndex n z) := by
  rw [shape,paths,q,polygonFin,polygon_grid _ (NeZero.pos n)]
  rfl

theorem shape_joined (b : Travel g) (v : Component g → Fin n → E3) : Joined g (shape v) :=
  paths_joined b (fun c => periodic_polygonFin (v c))

theorem fitted (b : Travel g) (a : Aligned g n) (p : Polygon v) : Fitted (shape v) v := by
  refine ⟨p,full_paths b (fun c => periodic_polygonFin (v c)),?_,?_,?_⟩
  · exact fun A t _ => ⟨part g A,clock g A t,rfl⟩
  · exact fun _ _ _ _ hs ht e => distinct_paths b p.embedded hs ht e
  · intro A
    obtain ⟨_,q⟩ := aligned_bottom a A
    obtain ⟨_,r⟩ := aligned_top a A
    exact ⟨⟨_,shape_node _ _ q⟩,⟨_,shape_node _ _ r⟩⟩

end LeanK6.Divisibility.Angular
end

