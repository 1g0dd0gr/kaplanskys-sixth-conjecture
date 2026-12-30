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
public import LeanK6.SphereIntegrality.LocalDecompositions.Regroup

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
variable {K W ι κ : Type} [NormedField K] [IsUltrametricDist K]
  [AddCommGroup W] [Module K W] [Fintype ι] [Fintype κ] {n : ℕ}
  {D Q : Pieces K W ι} {N : Bld K W n}

def Matches (D Q : Pieces K W ι) (N : Bld K W n) : Prop :=
  ∀ i j, i ≠ j → ∀ u, u ≠ 0 → N.val (Q.atIndex j (D.atIndex i u)) < N.val u

theorem matches_of_pure (h : D.Ortho N)
    (e : ∀ i j, i ≠ j → ∀ u, u ∈ D.space i → u ≠ 0 → N.val (Q.atIndex j u) < N.val u) :
    D.Matches Q N := by
  intro i j ij u ne
  by_cases z : D.atIndex i u = 0
  · rw [z,map_zero,mag_zero]
    exact mag_pos _ ne
  exact (e i j ij _ (D.mem i u) z).trans_le (h i u)

def joinMap (D Q : Pieces K W ι) : W →ₗ[K] W :=
  ∑ i, (Q.atIndex i).comp (D.atIndex i)

omit [IsUltrametricDist K] in
theorem join_pure (Q : Pieces K W ι) {i : ι} {u : W} (h : u ∈ D.space i) :
    D.joinMap Q u = Q.atIndex i u := by
  rw [joinMap, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by rw [D.off ne h,map_zero])]
  rw [D.fixed h]

theorem Matches.close (e : D.Matches Q N) {u : W} (hu : u ≠ 0) :
    N.val (D.joinMap Q u - u) < N.val u := by
  have eq : D.joinMap Q u - u = ∑ i, (Q.atIndex i (D.atIndex i u) - D.atIndex i u) := by
    simp only [sum_sub_distrib,D.total,joinMap,LinearMap.sum_apply,LinearMap.comp_apply]
  rw [eq]
  refine mag_sum_lt _ (mag_pos N hu) fun i _ => Q.bound_lt (mag_pos N hu) fun j => ?_
  rw [map_sub]
  by_cases ij : i = j
  · subst j
    rw [Q.idem,sub_self,mag_zero]
    exact mag_pos _ hu
  rw [Q.disj (Ne.symm ij),zero_sub,mag_neg]
  exact e i j ij u hu

theorem Matches.iso (e : D.Matches Q N) (u : W) : N.val (D.joinMap Q u) = N.val u := by
  by_cases hu : u = 0
  · rw [hu,map_zero]
  exact mag_sub N (e.close hu)

theorem Matches.bij (e : D.Matches Q N) : Function.Bijective (D.joinMap Q) := by
  obtain ⟨b,_⟩ := N.2
  let _ := b.finiteDimensional_of_finite
  suffices h : Function.Injective (D.joinMap Q) from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra hn
  have t := e.iso u
  rw [hu,mag_zero] at t
  exact (mag_pos N hn).ne t

def Matches.equiv (e : D.Matches Q N) : W ≃ₗ[K] W :=
  LinearEquiv.ofBijective _ e.bij

omit [IsUltrametricDist K] in
theorem join_proj (D Q : Pieces K W ι) (i : ι) (u : W) :
    Q.atIndex i (D.joinMap Q u) = D.joinMap Q (D.atIndex i u) := by
  rw [join_pure Q (D.mem i u),joinMap,LinearMap.sum_apply,map_sum]
  simp only [LinearMap.comp_apply]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => Q.disj ne.symm _),Q.idem]

theorem Matches.rev (e : D.Matches Q N) (h : D.Ortho N) : Q.Matches D N := by
  intro i j ne u hu
  obtain ⟨w,rfl⟩ := e.bij.2 u
  have hw : w ≠ 0 := by intro r; rw [r,map_zero] at hu; contradiction
  rw [join_proj,e.iso]
  by_cases z : D.atIndex i w = 0
  · rw [z,map_zero,map_zero,mag_zero]; exact mag_pos _ hw
  have r := (h j _).trans_lt ((e.close z).trans_le (h i w))
  rw [map_sub,D.disj ne.symm,sub_zero] at r
  exact r

theorem Matches.peak (e : D.Matches Q N) (h : Q.Ortho N) {i : ι} {u : W} (hu : u ≠ 0)
    (p : N.val (D.atIndex i u) = N.val u) : N.val (Q.atIndex i u) = N.val u := by
  have t := (h i _).trans_lt (e.close hu)
  rw [map_sub,join_proj] at t
  rw [← p, ← e.iso (D.atIndex i u)]
  exact (mag_sub N (x := D.joinMap Q (D.atIndex i u)) (y := Q.atIndex i u)
    (by rw [← neg_sub,mag_neg,e.iso,p]; exact t))


theorem Matches.ortho (e : D.Matches Q N) (h : Q.Ortho N) : D.Ortho N := by
  intro i u
  rw [← e.iso (D.atIndex i u),← e.iso u,← join_proj]
  exact h _ _

theorem Matches.shift {M : Bld K W n} {p : ι → ℝ}
    (en : D.Matches Q N) (em : D.Matches Q M) (s : Q.Shifts N M p) : D.Shifts N M p := by
  intro i u hu
  rw [← em.iso u,← en.iso u,join_pure Q hu,s i _ (Q.mem _ _)]

theorem Matches.agree {M L : Bld K W n} {p : ι → ℝ}
    (en : D.Matches Q N) (em : D.Matches Q M)
    (h : Q.Ortho M) (g : D.Ortho L) (s : Q.Shifts N M p) (r : D.Shifts N L p) :
    M = L := (en.shift em s).unique r (em.ortho h) g

omit [IsUltrametricDist K] in
theorem Ortho.move_of_iso (h : D.Ortho N) {L : W ≃ₗ[K] W}
    (iso : ∀ u, N.val (L u) = N.val u) : (D.move L).Ortho N := by
  intro i u
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [D.move_apply,iso,iso]
  exact h i v

variable {E : Pieces K W κ} [DecidableEq ι] {f : κ → ι}

omit [IsUltrametricDist K] in
theorem joined_group_projects (L : W ≃ₗ[K] W) (he : ∀ u, L u = (E.group f).joinMap Q u)
    (i : ι) (u : W) : Q.atIndex i (L u) = L ((E.group f).atIndex i u) := by
  rw [he,he,join_proj]

omit [IsUltrametricDist K] in
theorem joined_group (L : W ≃ₗ[K] W) (he : ∀ u, L u = (E.group f).joinMap Q u)
    {i : κ} {u : W} (hu : u ∈ E.space i) : L u ∈ Q.space (f i) := by
  rw [he,join_pure Q (E.group_mem f hu)]
  exact Q.mem _ _

theorem Ortho.lift {M : Bld K W n} {p : ι → ℝ} (h : E.Ortho N)
    (L : W ≃ₗ[K] W) (he : ∀ u, L u = (E.group f).joinMap Q u)
    (en : (E.group f).Matches Q N)
    (g : Q.Ortho M) (s : Q.Shifts N M p) :
    (E.move L).Ortho M ∧ (E.move L).Shifts N M (p ∘ f) := by
  have iso : ∀ u, N.val (L u) = N.val u := fun u => (congrArg N.val (he u)).trans (en.iso u)
  have sh (u : W) (i : κ) (hu : u ∈ E.space i) :
      M.val (L u) = Real.exp (p (f i)) * N.val (L u) :=
    s _ _ (joined_group L he hu)
  constructor
  · intro i u
    obtain ⟨v,rfl⟩ := L.surjective u
    apply le_trans _ (g (f i) (L v))
    rw [E.move_apply,joined_group_projects L he,s (f i) _ (show L ((E.group f).atIndex (f i) v) ∈ Q.space (f i)
      from ⟨L v,joined_group_projects L he _ v⟩),
      sh _ _ (E.mem _ _),iso,iso]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (congrArg N.val (E.index_group f i v)).ge.trans (h i _)
  · intro i u hu
    obtain ⟨v,rfl⟩ := L.surjective u
    exact sh v i ((E.move_mem _ _ _).mp hu)

end Pieces

end Tilt
end SphereIntegrality
end
