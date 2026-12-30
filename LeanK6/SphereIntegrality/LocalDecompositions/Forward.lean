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
public import LeanK6.SphereIntegrality.LocalDecompositions.Flags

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
open Module Finset HarmonicMaps
namespace Pieces
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {D Q R B : Pieces K W ι} {s : ι → ℝ} {N M L : Bld K W n}

theorem Matches.equivalent (e : D.Matches Q N) : D.Equivalent Q :=
  ⟨e.equiv,join_proj _ _⟩

theorem from_pure (g : Q.Ortho N)
    (e : ∀ i u, u ∈ D.space i → u ≠ 0 → ∀ j,
      N.val (Q.atIndex j u) = N.val u → j = i) : D.Ortho N ∧ D.Matches Q N := by
  classical
  have h : D.Ortho N := by
    intro k u
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => N.val (D.atIndex i u))
      (show (univ : Finset ι).Nonempty from ⟨k,mem_univ _⟩)
    apply le_trans (hi k (mem_univ _))
    by_cases z : D.atIndex i u = 0
    · rw [z,mag_zero]; exact mag_nonneg _ _
    have peak : N.val (Q.atIndex i (D.atIndex i u)) = N.val (D.atIndex i u) := by
      obtain ⟨j,hj⟩ := g.peak z
      rwa [e i _ (D.mem i u) z j hj] at hj
    have sm : N.val (∑ j ∈ univ.erase i, Q.atIndex i (D.atIndex j u)) <
        N.val (Q.atIndex i (D.atIndex i u)) := by
      rw [peak]
      refine mag_sum_lt N (mag_pos _ z) fun j hj => ?_
      by_cases r : D.atIndex j u = 0
      · rw [r,map_zero,mag_zero]; exact mag_pos _ z
      apply lt_of_lt_of_le _ (hi j (mem_univ _))
      exact (g i _).lt_of_ne fun eq =>
        (mem_erase.mp hj).1 (e j _ (D.mem j _) r i eq).symm
    have eq := mag_add N sm
    rw [add_sum_erase univ (fun j => Q.atIndex i (D.atIndex j u)) (mem_univ i),← map_sum,D.total,peak] at eq
    exact eq.ge.trans (g i u)
  exact ⟨h,matches_of_pure h fun i j ne u hu r =>
    (g j u).lt_of_ne (fun eq => ne (e _ _ hu r _ eq).symm)⟩

structure Advance (s : ι → ℝ) (D Q : Pieces K W ι) (M N : Bld K W n) : Prop where
  equiv : D.Equivalent Q
  step : ∀ u, u ≠ 0 → ∀ i, N.val (Q.atIndex i u) = N.val u →
    ∃ j, M.val (D.atIndex j u) = M.val u ∧ s j ≤ s i

omit [IsUltrametricDist K] in
theorem Advance.trans (e : Advance s D Q M N) (f : Advance s Q R N L) :
    Advance s D R M L := by
  refine ⟨e.equiv.trans f.equiv,fun u hu i hi => ?_⟩
  obtain ⟨j,hj,x⟩ := f.step u hu i hi
  obtain ⟨k,hk,y⟩ := e.step u hu j hj
  exact ⟨k,hk,y.trans x⟩

omit [IsUltrametricDist K] in
theorem Advance.refl (s : ι → ℝ) (D : Pieces K W ι) (M : Bld K W n) :
    Advance s D D M M := ⟨.refl _,fun _ _ i h => ⟨i,h,le_rfl⟩⟩

theorem Matches.advance (e : D.Matches Q N) (g : D.Ortho N) (s : ι → ℝ) :
    Advance s D Q N N := ⟨e.equivalent,fun _ hu i hi => ⟨i,(e.rev g).peak g hu hi,le_rfl⟩⟩

theorem opposed_of_middle (r : R.Ortho L) (a : Advance s D R M L) (b : Advance (-s) Q R N L) :
    D.Opposed Q s := by
  intro u hu
  obtain ⟨i,hi⟩ := r.peak hu
  obtain ⟨j,hj,e⟩ := a.step u hu i hi
  obtain ⟨k,hk,f⟩ := b.step u hu i hi
  exact ⟨j,k,active_ne hu hj,active_ne hu hk,e.trans (neg_le_neg_iff.mp f)⟩

theorem match_middle (inj : Function.Injective s)
    (e : ∀ i u, u ∈ B.space i → D.Slice Q s i u)
    (r : R.Ortho L) (a : Advance s D R M L) (b : Advance (-s) Q R N L) :
    B.Ortho L ∧ B.Matches R L := by
  apply from_pure r
  intro i u m hu j hj
  obtain ⟨k,hk,l⟩ := a.step u hu j hj
  obtain ⟨p,hp,f⟩ := b.step u hu j hj
  obtain ⟨x,y⟩ := e i u m
  exact inj (le_antisymm ((neg_le_neg_iff.mp f).trans (y _ (active_ne hu hp)))
    ((x _ (active_ne hu hk)).trans l))

theorem fixed_decomposition (inj : Function.Injective s)
    (r : R.Ortho L) (a : Advance s D R M L) (b : Advance (-s) Q R N L) :
    ∃ B : Pieces K W ι, ∀ R' Z, Ortho R' Z → Advance s D R' M Z → Advance (-s) Q R' N Z →
      B.Ortho Z ∧ B.Matches R' Z := by
  obtain ⟨β,_⟩ := L.2
  let _ := β.finiteDimensional_of_finite
  obtain ⟨B,e⟩ := decomposition (opposed_of_middle r a b) (a.equiv.trans b.equiv.symm) inj
  exact ⟨B,fun _ _ => match_middle inj e⟩

end Pieces

end Tilt
end SphereIntegrality
end
