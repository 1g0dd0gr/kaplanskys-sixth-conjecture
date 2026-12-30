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

public import LeanK6.Rigidity.Cohomology.Charts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The same open variety written in different coordinates. Transport the
normal-crossing patches without changing the boundary charts. Their
punctured parts pull back the same local systems, hence have the same
finite joint monodromy, also at crossings.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC

universe u v

set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 93000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 5200

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {j : C(X, Y)} {d : ℕ} (e : Z ≃ₜ X)

theorem range_comp_homeo (j : C(X, Y)) :
    Set.range (j.comp e.toContinuousMap) = Set.range j := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, congrArg j (e.apply_symm_apply x)⟩

def oldPoint (j : C(X, Y)) (y : ↥((Set.range (j.comp e.toContinuousMap))ᶜ)) :
    ↥((Set.range j)ᶜ) :=
  ⟨y.val, by rw [← range_comp_homeo e j]; exact y.property⟩

def Patch.reparam {J : Type} [Fintype J] [Nonempty J]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (P : Patch J F j) : Patch J F (j.comp e.toContinuousMap) where
  whole := P.whole
  part := e.symm.toContinuousMap.comp P.part
  full := P.full
  restrict := e.symm.isOpenEmbedding.comp P.restrict
  square z := (P.square z).trans (congrArg j (e.apply_symm_apply (P.part z))).symm
  precise z h := P.precise z ((range_comp_homeo e j) ▸ h)

namespace Boundary

variable (A : Boundary j d)

def reparam : Boundary (j.comp e.toContinuousMap) d where
  emb := A.emb.comp e.isOpenEmbedding
  count y := A.count (oldPoint e j y)
  pos y := A.pos (oldPoint e j y)
  bound y := A.bound (oldPoint e j y)
  patch y := by
    letI : Nonempty (Fin (A.count (oldPoint e j y))) :=
      Fin.pos_iff_nonempty.mp (A.pos (oldPoint e j y))
    exact Patch.reparam e (A.patch (oldPoint e j y))
  center y := by exact A.center (oldPoint e j y)

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {I : Type v}
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

/-- Finiteness of the whole image of the fundamental group of every
punctured patch, based at its canonical punctured point. -/
def JointFinite : Prop :=
  ∀ y, letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
       (Set.range ((D.pullback (A.patch y).part).holonomy (SNC.middle _, 0))).Finite

theorem joint_of_marked (o : X) (h : A.Marked o D) : A.JointFinite D := by
  intro y
  letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
  obtain ⟨s, t⟩ := h y
  exact external_finite (Fin (A.count y)) 0 (A.patch y).part s D t

theorem joint_trace_of_marked [FiniteDimensional ℂ V] [Nontrivial V]
    (o : X) (h : A.Marked o D) : A.JointFinite (D.changeGroup (endZero ℂ V)) := by
  intro y
  letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
  obtain ⟨s, t⟩ := h y
  exact external_endZero_finite ℂ V (Fin (A.count y)) 0 (A.patch y).part s D t

theorem middle_of_joint (h : A.JointFinite D) : A.IsMiddle D := by
  intro y
  letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
  exact middle_of_finite (Fin (A.count y)) _ (D.pullback (A.patch y).part) 0 (h y)

theorem pullback_back {P : Type*} [TopologicalSpace P] (f : C(P, X)) :
    (D.pullback e.toContinuousMap).pullback (e.symm.toContinuousMap.comp f) = D.pullback f := by
  change D.pullback (e.toContinuousMap.comp (e.symm.toContinuousMap.comp f)) = D.pullback f
  exact congrArg D.pullback (ContinuousMap.ext fun x => e.apply_symm_apply (f x))

theorem joint_reparam (h : A.JointFinite D) :
    (A.reparam e).JointFinite (D.pullback e.toContinuousMap) := by
  intro y
  let b := oldPoint e j y
  letI : Nonempty (Fin (A.count b)) := Fin.pos_iff_nonempty.mp (A.pos b)
  change (Set.range (((D.pullback e.toContinuousMap).pullback
    (e.symm.toContinuousMap.comp (A.patch b).part)).holonomy (SNC.middle _, 0))).Finite
  rw [pullback_back e D]
  exact h b

end Boundary
end LeanK6.PeriodMaps.Sphere.Geo.SNC
