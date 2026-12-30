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

public import LeanK6.Rigidity.Cohomology.Restrict

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Transfer from an open which is the whole space. The restriction and
ordinary direct image are inverse equivalences on sheaves, so the
degreewise direct image preserves quasi-isomorphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 5000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (j : C(X, Y)) (hj : IsOpenEmbedding j) (sj : Function.Surjective j)

include sj in
theorem totalUnit_iso (M : Sh Y) : IsIso (toOpenImage j hj M) := by
  apply toOpenImage_iso
  intro U
  apply res_bijective_eq
  refine le_antisymm (image_pre_le _ _ _) ?_
  intro y hy
  obtain ⟨x, rfl⟩ := sj y
  exact ⟨x, hy, rfl⟩

def totalUnit (M : Sh Y) : M ≅ (push j).obj ((restrict j hj).obj M) :=
  letI := totalUnit_iso j hj sj M
  asIso (toOpenImage j hj M)

def totalEquivalence : Sh Y ≌ Sh X :=
  CategoryTheory.Equivalence.mk (restrict j hj) (push j)
    (NatIso.ofComponents (totalUnit j hj sj) (by
      intro M N f
      apply eq_of_components
      intro U s
      exact res_map f (image_pre_le j hj U) s))
    (NatIso.ofComponents (restrictPush j hj) (by
      intro M N f
      apply eq_of_components
      intro U s
      exact res_map f (pre_image_open j hj U).ge s))

theorem single_push_comparison {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {M : C} {N : D} (e : N ≅ F.obj M) {K : CochainComplex C ℕ}
    (f : (CochainComplex.single₀ C).obj M ⟶ K) [QuasiIso f] :
    ∃ g : (CochainComplex.single₀ D).obj N ⟶
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K, QuasiIso g := by
  let a : (CochainComplex.single₀ D).obj N ≅
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((CochainComplex.single₀ C).obj M) :=
    (CochainComplex.single₀ D).mapIso e ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).app M).symm
  exact ⟨a.hom ≫ (F.mapHomologicalComplex (ComplexShape.up ℕ)).map f, by infer_instance⟩

include sj in
theorem totalComparison (M : Sh Y) {K : CochainComplex (Sh X) ℕ}
    (f : (CochainComplex.single₀ (Sh X)).obj ((restrict j hj).obj M) ⟶ K)
    [QuasiIso f] :
    ∃ g : (CochainComplex.single₀ (Sh Y)).obj M ⟶
        ((push j).mapHomologicalComplex (ComplexShape.up ℕ)).obj K, QuasiIso g := by
  have : (push j).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : (push j).IsEquivalence :=
    inferInstanceAs (totalEquivalence j hj sj).inverse.IsEquivalence
  exact single_push_comparison (push j) (totalUnit j hj sj M) f

end LeanK6.PeriodMaps.Sphere.Geo.Derived
