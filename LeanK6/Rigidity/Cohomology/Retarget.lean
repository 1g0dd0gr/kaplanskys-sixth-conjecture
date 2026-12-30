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

public import LeanK6.Rigidity.Cohomology.Reparam

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Changing the ambient compactification by a homeomorphism. The punctured
part of each chart stays fixed. For vanishing of H¹ in either direction
we apply the first Leray injection once more, to the homeomorphism.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo

universe u v

set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 110000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 5600

variable {X Y Z V : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V] {I : Type v} (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)
  (j : C(X, Y)) (e : Y ≃ₜ Z)

namespace Derived

theorem first_push (q : C(Y, Z)) (zero : Subsingleton (First (directImage D j))) :
    Subsingleton (First (directImage D (q.comp j))) := by
  have inj := leray_injective q (Injective.ι (directImage D j))
  exact ⟨fun x y => inj (Subsingleton.elim _ _)⟩

theorem first_retarget :
    Subsingleton (First (directImage D (e.toContinuousMap.comp j))) ↔
      Subsingleton (First (directImage D j)) := by
  refine ⟨fun h => ?_, first_push D j e.toContinuousMap⟩
  have eq : e.symm.toContinuousMap.comp (e.toContinuousMap.comp j) = j :=
    ContinuousMap.ext fun x => e.symm_apply_apply (j x)
  exact eq ▸ first_push D _ e.symm.toContinuousMap h

end Derived

namespace SNC

def sourcePoint (y : ↥((Set.range (e.toContinuousMap.comp j))ᶜ)) : ↥((Set.range j)ᶜ) :=
  ⟨e.symm y.val, by
    rintro ⟨x, hx⟩
    exact y.property ⟨x, (congrArg e hx).trans (e.apply_symm_apply y.val)⟩⟩

variable {j} {d : ℕ}

def Patch.retarget {J : Type} [Fintype J] [Nonempty J]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (P : Patch J F j) : Patch J F (e.toContinuousMap.comp j) where
  whole := e.toContinuousMap.comp P.whole
  part := P.part
  full := e.isOpenEmbedding.comp P.full
  restrict := P.restrict
  square z := congrArg e (P.square z)
  precise z h := by
    obtain ⟨x, hx⟩ := h
    exact P.precise z ⟨x, e.injective hx⟩

namespace Boundary

variable (A : Boundary j d)

def retarget : Boundary (e.toContinuousMap.comp j) d where
  emb := e.isOpenEmbedding.comp A.emb
  count y := A.count (sourcePoint j e y)
  pos y := A.pos (sourcePoint j e y)
  bound y := A.bound (sourcePoint j e y)
  patch y := by
    letI : Nonempty (Fin (A.count (sourcePoint j e y))) :=
      Fin.pos_iff_nonempty.mp (A.pos (sourcePoint j e y))
    exact Patch.retarget e (A.patch (sourcePoint j e y))
  center y := by
    exact (congrArg e (A.center (sourcePoint j e y))).trans (e.apply_symm_apply y.val)

theorem joint_retarget (h : A.JointFinite D) : (A.retarget e).JointFinite D := by
  intro y
  exact h (sourcePoint j e y)

end Boundary
end SNC
end LeanK6.PeriodMaps.Sphere.Geo
