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
public import LeanK6.SphereIntegrality.HarmonicMaps.Reduce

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

structure Pieces (K W ι : Type) [Field K] [AddCommGroup W] [Module K W] [Fintype ι] where
  atIndex : ι → W →ₗ[K] W
  idem : ∀ i u, atIndex i (atIndex i u) = atIndex i u
  disj : ∀ {i j}, i ≠ j → ∀ u, atIndex i (atIndex j u) = 0
  total : ∀ u, ∑ i, atIndex i u = u

namespace Pieces
variable {K W ι κ : Type} [Field K] [AddCommGroup W] [Module K W]
    [Fintype ι] [Fintype κ] (D : Pieces K W ι)

def space (i : ι) : Submodule K W := LinearMap.range (D.atIndex i)

theorem mem (i : ι) (u : W) : D.atIndex i u ∈ D.space i := ⟨_,rfl⟩

theorem fixed {i : ι} {u : W} (h : u ∈ D.space i) : D.atIndex i u = u := by
  obtain ⟨v,rfl⟩ := h
  exact D.idem i v

theorem off {i j : ι} {u : W} (e : i ≠ j) (h : u ∈ D.space j) : D.atIndex i u = 0 := by
  obtain ⟨v,rfl⟩ := h
  exact D.disj e v

theorem project_sum {u : ι → W} (h : ∀ i, u i ∈ D.space i) (j : ι) :
    D.atIndex j (∑ i, u i) = u j := by
  rw [map_sum,Finset.sum_eq_single_of_mem j (mem_univ _)
    (fun i _ hi => D.off (Ne.symm hi) (h _))]
  exact D.fixed (h _)

theorem internal [DecidableEq ι] : IsInternal D.space := by
  apply isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · apply iSupIndep_def.mpr
    intro i
    have le : (⨆ j, ⨆ (_ : j ≠ i), D.space j) ≤ LinearMap.ker (D.atIndex i) :=
      iSup_le fun j => iSup_le fun e => fun _ h => D.off e.symm h
    exact Submodule.disjoint_def.mpr fun x hx h =>
      (D.fixed hx).symm.trans (LinearMap.mem_ker.mp (le h))
  · apply eq_top_iff.mpr
    intro u _
    rw [← D.total u]
    exact Submodule.sum_mem _ fun i _ => (le_iSup D.space i) (D.mem i u)

section Make
variable [DecidableEq ι] {V : ι → Submodule K W} (h : IsInternal V)

def takePart (i : ι) : W →ₗ[K] W :=
  (V i).subtype.comp ((DirectSum.component K ι (fun j => V j) i).comp
    (LinearEquiv.ofBijective (coeLinearMap V) h).symm.toLinearMap)

omit [Fintype ι] in
theorem take_mem (i : ι) (u : W) : takePart h i u ∈ V i :=
  ((LinearEquiv.ofBijective (coeLinearMap V) h).symm u i).property

omit [Fintype ι] in
theorem take_same {i : ι} {u : W} (hu : u ∈ V i) : takePart h i u = u :=
  congrArg Subtype.val (h.ofBijective_coeLinearMap_of_mem hu)

omit [Fintype ι] in
theorem take_other {i j : ι} (e : i ≠ j) {u : W} (hu : u ∈ V j) : takePart h i u = 0 :=
  congrArg Subtype.val (h.ofBijective_coeLinearMap_of_mem_ne e.symm hu)

def ofInternal : Pieces K W ι where
  atIndex := takePart h
  idem i v := take_same h (take_mem h i v)
  disj e v := take_other h e (take_mem h _ v)
  total u := by
    have dec : ∃ v : ∀ i, V i, u = ∑ i, (v i : W) := by
      have hu := h.submodule_iSup_eq_top.ge (Submodule.mem_top (x := u))
      obtain ⟨g,hg⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hu
      exact ⟨fun i => ⟨g i,hg.1 i⟩,hg.2.symm.trans (Finsupp.sum_fintype _ _ fun _ => rfl)⟩
    obtain ⟨v,rfl⟩ := dec
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,Finset.sum_eq_single_of_mem i (mem_univ _)
      (fun j _ he => take_other h he.symm (v j).property)]
    exact take_same h (v i).property

theorem ofInternal_space (i : ι) : (ofInternal h).space i = V i := by
  ext u
  exact ⟨fun ⟨v,e⟩ => e ▸ take_mem h i v,fun hu => ⟨u,take_same h hu⟩⟩

end Make

def move (L : W ≃ₗ[K] W) : Pieces K W ι where
  atIndex i := L.toLinearMap.comp ((D.atIndex i).comp L.symm.toLinearMap)
  idem i v := by simp [D.idem]
  disj e v := by simp [D.disj e]
  total u := by simp [← map_sum,D.total]

theorem move_apply (L : W ≃ₗ[K] W) (i : ι) (u : W) :
    (D.move L).atIndex i (L u) = L (D.atIndex i u) := by
  simp [move]

theorem move_mem (L : W ≃ₗ[K] W) (i : ι) (u : W) :
    L u ∈ (D.move L).space i ↔ u ∈ D.space i := by
  constructor
  · intro h
    have e := (D.move L).fixed h
    rw [move_apply] at e
    exact ⟨u,L.injective e⟩
  · intro h
    exact ⟨L u,by rw [move_apply,D.fixed h]⟩

end Pieces

end Tilt
end SphereIntegrality
end
