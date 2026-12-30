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

public import LeanK6.Rigidity.Cohomology.Global
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, line 824. Degree zero and uniqueness of the unshifted extension.

Taking degree zero of the canonical comparison at a Deligne step recovers
the ordinary restriction map to the preceding stage. Consequently any sheaf
representative of these truncations is canonically the pushforward of its
restriction to the open stratum. This transports vanishing to every such
representative.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TopologicalSpace Opposite Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 5000

theorem iso_of_single_zero {C : Type*} [Category C] [Abelian C] {P Q : C}
    (g : P ⟶ Q) (h : QuasiIsoAt ((CochainComplex.single₀ C).map g) 0) : IsIso g := by
  rw [quasiIsoAt_iff_isIso_homologyMap] at h
  exact (NatIso.isIso_map_iff (homologyFunctorSingleIso C (ComplexShape.up ℕ) 0) g).mp h

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem imageUnit_zero (k : C(X, Y)) (hk : IsOpenEmbedding k) (F : Sh X)
    (I : InjectiveResolution F) : QuasiIsoAt (imageUnit k F I) 0 := by
  have h := imageUnit_quasiIso k hk F I 1 Nat.one_pos (by
    intro y _ U hy
    exact ⟨U, hy, le_rfl, fun n hn => (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ hn)).elim⟩)
  rw [quasiIso_truncLEMap_iff] at h
  exact h ⟨0, Nat.one_pos⟩ 0 rfl

theorem first_iso {M N : Sh Y} (e : M ≅ N) (h : Subsingleton (First N)) :
    Subsingleton (First M) := by
  constructor
  intro x y
  have r (z : First M) :
      Sheaf.H.map e.inv 1 (Sheaf.H.map e.hom 1 z) = z := by
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  have e' := h.elim (Sheaf.H.map e.hom 1 x) (Sheaf.H.map e.hom 1 y)
  exact (r x).symm.trans ((congrArg (Sheaf.H.map e.inv 1) e').trans (r y))

theorem iso_sections {M N : Sh Y} (f : M ⟶ N) [IsIso f] (U : Opens Y) :
    Function.Bijective (f.hom.app (op U)) :=
  ConcreteCategory.bijective_of_isIso
    ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).map f)

theorem res_bijective_comp (M : Sh Y) {U W V : Opens Y} (e : U ≤ W) (h : W ≤ V)
    (b : Function.Bijective (res M e)) (c : Function.Bijective (res M h)) :
    Function.Bijective (res M (e.trans h)) := by
  have eq : (res M (e.trans h) : Sec M V → Sec M U) =
      (res M e) ∘ (res M h) := funext fun t => (res_res M e h t).symm
  rw [eq]
  exact b.comp c

end LeanK6.PeriodMaps.Sphere.Geo.Derived

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Derived
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 75000
set_option synthInstance.maxSize 1500
set_option maxRecDepth 5000

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {L : Type*}
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) L) (M : Sh Y)

theorem iso_stageRestriction (h : A.Deligne D M) (n : ℕ) (hn : n < d) :
    IsIso (A.stageRestriction M n) := by
  let I := InjectiveResolution.of (A.stageSheaf M n)
  have e := (h.2 n hn I).2
  rw [quasiIso_truncLEMap_iff] at e
  have a := e ⟨0, Nat.succ_pos _⟩ 0 rfl
  have b := imageUnit_zero _ (A.nextStage_open n) _ I
  apply iso_of_single_zero
  unfold deligneMap at a
  exact quasiIsoAt_of_comp_right _ (imageUnit (A.nextStage n) _ I) 0

/-- The part of an ambient open lying in the indicated stage. -/
abbrev cut (n : ℕ) (U : Opens Y) : Opens Y :=
  A.stageOpen n (pre (A.includeStage n) U)

theorem cut_zero (U : Opens Y) : A.cut 0 U = imageOpen j A.emb (pre j U) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x.val ∈ Set.range j := by rw [← A.stage_zero]; exact x.property
    obtain ⟨t, ht⟩ := hx0
    exact ⟨t, (show j t ∈ U by rw [ht]; exact hx), ht⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨j x, A.stage_contains 0 x⟩, hx, rfl⟩

theorem cut_top (U : Opens Y) : A.cut d U = U := by
  refine le_antisymm (image_pre_le _ (A.includeStage_open d) _) ?_
  intro y hy
  have ey : y ∈ A.stage d := A.stage_top.symm ▸ (show y ∈ (⊤ : Opens Y) from trivial)
  exact ⟨⟨y, ey⟩, hy, rfl⟩

theorem cut_le (n : ℕ) (U : Opens Y) : A.cut n U ≤ U :=
  image_pre_le _ (A.includeStage_open n) _

theorem cut_bijective (h : A.Deligne D M) (U : Opens Y) (n : ℕ) (hn : n ≤ d) :
    Function.Bijective (res M (A.cut_le n U)) := by
  induction hn using Nat.decreasingInduction with
  | self => exact res_bijective_eq M _ (A.cut_top U)
  | of_succ n hn ih =>
    have a := A.iso_stageRestriction D M h n hn
    have b := iso_sections (A.stageRestriction M n) (pre (A.includeStage (n+1)) U)
    exact res_bijective_comp M (A.stageOpen_le n (pre (A.includeStage (n+1)) U))
      (A.cut_le (n+1) U) b ih

/-- The canonical map from the sheaf to the pushforward of its restriction is invertible. -/
theorem deligne_unit_iso (h : A.Deligne D M) : IsIso (toOpenImage j A.emb M) := by
  apply toOpenImage_iso
  intro U
  have e := A.cut_zero U
  exact res_bijective_comp M e.ge (A.cut_le 0 U)
    (res_bijective_eq M _ e.symm) (A.cut_bijective D M h U 0 (Nat.zero_le _))

theorem deligne_iso (h : A.Deligne D M) : Nonempty (M ≅ directImage D j) := by
  have := A.deligne_unit_iso D M h
  obtain ⟨e⟩ := h.1
  exact ⟨asIso (toOpenImage j A.emb M) ≪≫ (Derived.push j).mapIso e⟩

open LocalSystems.Edge in
/-- The ordinary image gives a representative of the intermediate
extension, and H¹ vanishes for every sheaf representing it. -/
theorem intermediate_first [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [FiniteDimensional ℂ V] [Nontrivial V] (o : X) (marked : A.Marked o D)
    (s : Set (FundamentalGroup X o)) (a : Seen j o s) (r : ℕ)
    (N : Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : (FundamentalGroup X o ⧸ N) →* Module.End ℂ E) (rigid : Rigid ρ)
    (inc : Summand (Adjoint.adj (Changes.algebra D o)) (ρ.comp (QuotientGroup.mk' N))) :
    let B := D.changeGroup (endZero ℂ V)
    A.Deligne B (directImage B j) ∧
      ∀ M : Sh Y, A.Deligne B M → Nonempty (M ≅ directImage B j) ∧
        Subsingleton (Sheaf.H.{0} M 1) := by
  have e := A.deligne_zero D o marked s a r N rels ord ρ rigid inc
  refine ⟨e.1, ?_⟩
  intro M h
  obtain ⟨u⟩ := A.deligne_iso _ M h
  exact ⟨⟨u⟩, first_iso u e.2⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
