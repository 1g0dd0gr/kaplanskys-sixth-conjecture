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

public import LeanK6.Rigidity.Cohomology.Truncate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A nonnegative cochain complex quasi-isomorphic to a sheaf in degree
zero admits a quasi-isomorphism from that sheaf. In degree zero there
are no boundaries, so a quasi-isomorphism in the other direction can be
traversed by lifting cycles. This gives comparison maps even when the
Deligne construction changes representatives between consecutive steps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

set_option maxHeartbeats 600000
set_option maxRecDepth 4500

variable {C : Type*} [Category C] [Abelian C]
  {M : C} {K L : CochainComplex C ℕ}

theorem cycles_zero_iso (φ : L ⟶ K) [QuasiIso φ] : IsIso (cyclesMap φ 0) := by
  have e : cyclesMap φ 0 =
      L.isoHomologyπ₀.hom ≫ homologyMap φ 0 ≫ K.isoHomologyπ₀.inv := by
    rw [CochainComplex.isoHomologyπ₀_inv_naturality, Iso.hom_inv_id_assoc]
  rw [e]
  infer_instance

theorem lift_single (φ : L ⟶ K) [QuasiIso φ]
    (f : (CochainComplex.single₀ C).obj M ⟶ K) :
    ∃ g : (CochainComplex.single₀ C).obj M ⟶ L, g ≫ φ = f := by
  have := cycles_zero_iso φ
  have h : f.f 0 ≫ K.d 0 1 = 0 := by
    rw [f.comm, single_obj_d, zero_comp]
  let c : M ⟶ K.cycles 0 := K.liftCycles (i := 0) (f.f 0) 1 (by simp) h
  let k : M ⟶ L.X 0 := c ≫ inv (cyclesMap φ 0) ≫ L.iCycles 0
  have hk : k ≫ L.d 0 1 = 0 := by
    unfold k
    rw [Category.assoc, Category.assoc, iCycles_d, comp_zero, comp_zero]
  refine ⟨(CochainComplex.fromSingle₀Equiv L M).symm ⟨k, hk⟩, ?_⟩
  apply (CochainComplex.fromSingle₀Equiv K M).injective
  apply Subtype.ext
  change ((CochainComplex.fromSingle₀Equiv L M).symm ⟨k, hk⟩).f 0 ≫ φ.f 0 = f.f 0
  rw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  unfold k
  rw [Category.assoc, Category.assoc, ← cyclesMap_i, IsIso.inv_hom_id_assoc]
  exact K.liftCycles_i _ _ _ _

theorem backward_single (φ : L ⟶ K) [QuasiIso φ]
    (f : (CochainComplex.single₀ C).obj M ⟶ K) [QuasiIso f] :
    ∃ g : (CochainComplex.single₀ C).obj M ⟶ L, QuasiIso g := by
  obtain ⟨g, e⟩ := lift_single φ f
  refine ⟨g, (quasiIso_iff_comp_right g φ).mp ?_⟩
  rw [e]
  infer_instance

theorem single_trunc_iso (M : C) (c : ℕ) (hc : 0 < c) :
    IsIso (HomologicalComplex.ιTruncLE ((CochainComplex.single₀ C).obj M) (below c)) := by
  rw [isIso_ιTruncLE_iff]
  constructor
  intro n hn
  exact isZero_single_obj_X (ComplexShape.up ℕ) 0 M n (Ne.symm (hn ⟨0, hc⟩))

theorem comparison_truncated (f : (CochainComplex.single₀ C).obj M ⟶ K)
    (c : ℕ) (hc : 0 < c) (q : QuasiIso (truncLEMap f (below c))) :
    ∃ g : (CochainComplex.single₀ C).obj M ⟶ HomologicalComplex.truncLE K (below c),
      QuasiIso g := by
  have := single_trunc_iso M c hc
  refine ⟨inv (HomologicalComplex.ιTruncLE _ (below c)) ≫ truncLEMap f (below c), ?_⟩
  infer_instance

end LeanK6.PeriodMaps.Sphere.Geo.Derived
