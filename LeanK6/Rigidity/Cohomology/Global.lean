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

public import LeanK6.Rigidity.Cohomology.Filtration
public import LeanK6.Rigidity.Cohomology.Patch
public import LeanK6.Rigidity.Cohomology.Step

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, line 824. Global unshifted intermediate extension in the normal crossing
filtration. Let M = j_*E. At each stage the direct image from the preceding open
equals M on that stage. At step n+1, push forward an injective resolution and
truncate in degrees at most n. The resulting complex is quasi-isomorphic to
the restriction of M placed in degree zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TopologicalSpace Opposite Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Derived
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 75000
set_option synthInstance.maxSize 1300
set_option maxRecDepth 5000

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {L : Type*}
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) L)

abbrev stageSheaf (M : Sh Y) (n : ℕ) : Sh ↥(A.stage n) :=
  (restrict (A.includeStage n) (A.includeStage_open n)).obj M

abbrev onStage (n : ℕ) : Sh ↥(A.stage n) :=
  A.stageSheaf (directImage D j) n

abbrev stageOpen (n : ℕ) (U : Opens ↥(A.stage n)) : Opens Y :=
  imageOpen (A.includeStage n) (A.includeStage_open n) U

abbrev sourceOpen (n : ℕ) (U : Opens ↥(A.stage n)) : Opens X :=
  pre j (A.stageOpen n U)

theorem stageOpen_mono (n : ℕ) {U W : Opens ↥(A.stage n)} (h : U ≤ W) :
    A.stageOpen n U ≤ A.stageOpen n W := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, h hy, rfl⟩

theorem stageOpen_le (n : ℕ) (U : Opens ↥(A.stage (n+1))) :
    A.stageOpen n (pre (A.nextStage n) U) ≤ A.stageOpen (n+1) U := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨A.nextStage n y, hy, rfl⟩

theorem sourceOpen_eq (n : ℕ) (U : Opens ↥(A.stage (n+1))) :
    A.sourceOpen n (pre (A.nextStage n) U) = A.sourceOpen (n+1) U := by
  ext x
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨A.nextStage n z, hz, e⟩
  · rintro ⟨z, hz, e⟩
    change z.val = j x at e
    have hx : z.val ∈ A.stage n := e.symm ▸ A.stage_contains n x
    exact ⟨⟨z.val, hx⟩, hz, e⟩

/-- Canonical comparison on a single step of the filtration. -/
def stageRestriction (M : Sh Y) (n : ℕ) :
    A.stageSheaf M (n+1) ⟶ (Derived.push (A.nextStage n)).obj (A.stageSheaf M n) :=
  components _ _ (fun U => res M (A.stageOpen_le n U)) (by
    intro U W h s
    have r : pre (A.nextStage n) U ≤ pre (A.nextStage n) W := fun _ ht => h ht
    change res M (A.stageOpen_le n U) (res M (A.stageOpen_mono (n+1) h) s) =
      res M (A.stageOpen_mono n r) (res M (A.stageOpen_le n W) s)
    rw [res_res, res_res])

def deligneMap (M : Sh Y) (n : ℕ) (I : InjectiveResolution (A.stageSheaf M n)) :
    (CochainComplex.single₀ (Sh ↥(A.stage (n+1)))).obj (A.stageSheaf M (n+1)) ⟶
      ((Derived.push (A.nextStage n)).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  (CochainComplex.single₀ (Sh ↥(A.stage (n+1)))).map (A.stageRestriction M n) ≫
    imageUnit (A.nextStage n) _ I

theorem stageMap_iso (n : ℕ) : IsIso (A.stageRestriction (directImage D j) n) := by
  have bij (U : Opens ↥(A.stage (n+1))) :
      Function.Bijective ((A.stageRestriction (directImage D j) n).hom.app (op U)) :=
    res_bijective_eq (localSystem D) (A.sourceOpen_eq n U).le (A.sourceOpen_eq n U)
  have m : Mono (A.stageRestriction (directImage D j) n) := mono_of_sections _ fun U => (bij U).injective
  have e : Epi (A.stageRestriction (directImage D j) n) := by
    apply epi_of_lifts
    intro U t y hy
    obtain ⟨s, hs⟩ := (bij U).surjective t
    refine ⟨U, hy, le_rfl, s, ?_⟩
    rw [res_id]
    exact hs
  exact isIso_of_mono_of_epi _

section Chart

variable {J : Type} [Fintype J] [Nonempty J] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : Patch J F j)

theorem stageOpen_pre (n : ℕ) (h : Fintype.card J = n+1)
    (W : Opens (Poly J false × F)) :
    A.stageOpen n (pre (A.nextStage n)
      (pre (A.includeStage (n+1)) (imageOpen P.whole P.full W))) =
      imageOpen P.whole P.full (punctured J F W) := by
  ext y
  constructor
  · rintro ⟨v, ⟨t, ht, et⟩, rfl⟩
    refine ⟨t, ⟨ht, ?_⟩, et⟩
    change t ∈ (SNC.center J F)ᶜ
    rw [← A.stage_preimage P h]
    change P.whole t ∈ A.stage n
    change P.whole t = v.val at et
    exact et.symm ▸ v.property
  · rintro ⟨t, ht, rfl⟩
    have hc : t ∈ P.whole ⁻¹' (A.stage n : Set Y) := by
      rw [A.stage_preimage P h]
      exact ht.2
    exact ⟨⟨P.whole t, hc⟩, ⟨t, ht.1, rfl⟩, rfl⟩

theorem stageOpen_acyclic (h : Unchanged J F (D.pullback P.part) 0)
    (n : ℕ) (hn : Fintype.card J = n+1)
    (y : ↥(A.stage (n+1))) (hy : P.whole (origin J F) = y.val)
    (U : Opens ↥(A.stage (n+1))) (hu : y ∈ U) :
    ∃ W : Opens ↥(A.stage (n+1)), y ∈ W ∧ W ≤ U ∧ ∀ i,
      i+1 < n+1 → AcyclicOn (A.onStage D n) (pre (A.nextStage n) W) i := by
  obtain ⟨s, hs, a, _, T, _⟩ := h
  letI : NeZero s := ⟨hs.ne'⟩
  let O := pre P.whole (A.stageOpen (n+1) U)
  have ho : origin J F ∈ O := ⟨y, hu, hy.symm⟩
  obtain ⟨B, hb, hB, ac⟩ :=
    chart_acyclic P A.emb.injective D s (a, 0) T O (origin J F) ho rfl
  let W := pre (A.includeStage (n+1)) (imageOpen P.whole P.full B)
  refine ⟨W, ⟨_, hb, hy⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, ht, et⟩ := hv
    obtain ⟨z, hz, ez⟩ := hB ht
    have e : z = v := Subtype.ext (ez.trans et)
    exact e ▸ hz
  · intro i hi
    have ha := ac i (by rw [hn]; exact hi)
    rw [chart, acyclic_restrict] at ha
    rw [onStage, stageSheaf, acyclic_restrict]
    rw [← A.stageOpen_pre P n hn] at ha
    exact ha

end Chart

theorem stage_acyclic (h : A.IsMiddle D) (n : ℕ)
    (y : ↥(A.stage (n+1))) (hy : y ∉ Set.range (A.nextStage n))
    (U : Opens ↥(A.stage (n+1))) (hu : y ∈ U) :
    ∃ W : Opens ↥(A.stage (n+1)), y ∈ W ∧ W ≤ U ∧ ∀ i,
      i+1 < n+1 → AcyclicOn (A.onStage D n) (pre (A.nextStage n) W) i := by
  obtain ⟨ha, he⟩ := A.new_point n y hy
  let z : ↥((Set.range j)ᶜ) := ⟨y.val, ha⟩
  letI : Nonempty (Fin (A.count z)) := Fin.pos_iff_nonempty.mp (A.pos z)
  exact A.stageOpen_acyclic D (A.patch z) (h z) n ((Fintype.card_fin _).trans he)
    y (A.center z) U hu

/-- One of the standard unshifted Deligne truncation arrows, with the
same sheaf on every stage and arbitrary choice of injective resolution. -/
theorem stage_quasiIso (h : A.IsMiddle D) (n : ℕ)
    (I : InjectiveResolution (A.onStage D n)) :
    QuasiIso (truncLEMap (A.deligneMap (directImage D j) n I) (below (n+1))) := by
  have hφ := imageUnit_quasiIso (A.nextStage n) (A.nextStage_open n)
    (A.onStage D n) I (n+1) (Nat.succ_pos _) (A.stage_acyclic D h n)
  have := A.stageMap_iso D n
  rw [quasiIso_truncLEMap_iff] at hφ ⊢
  intro i m e
  have := hφ i m e
  unfold deligneMap
  infer_instance

/-- The unshifted Deligne extension criterion in concrete sheaf complexes.
The stages start at the open image and end at the entire ambient space.
At step n+1 the smart truncation retains precisely degrees at most n. -/
def Deligne (M : Sh Y) : Prop :=
  Nonempty ((restrict j A.emb).obj M ≅ localSystem D) ∧
  ∀ n : ℕ, n < d →
    ∀ I : InjectiveResolution (A.stageSheaf M n),
      QuasiIso (HomologicalComplex.ιTruncLE ((CochainComplex.single₀ _).obj (A.stageSheaf M (n+1)))
        (below (n+1))) ∧
      QuasiIso (truncLEMap (A.deligneMap M n I) (below (n+1)))

theorem directImage_deligne (h : A.IsMiddle D) : A.Deligne D (directImage D j) :=
  ⟨⟨restrictPush j A.emb _⟩, fun n _ I =>
    ⟨single_quasiIso_truncated _ _ (Nat.succ_pos _), A.stage_quasiIso D h n I⟩⟩

open LocalSystems.Edge in
/-- Each rank, including a rank-one constituent, is covered by the same
unshifted intermediate-extension and vanishing calculation. -/
theorem deligne_zero [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [FiniteDimensional ℂ V] [Nontrivial V] (o : X) (marked : A.Marked o D)
    (s : Set (FundamentalGroup X o)) (a : Seen j o s) (r : ℕ)
    (N : Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : (FundamentalGroup X o ⧸ N) →* Module.End ℂ E) (rigid : Rigid ρ)
    (inc : Summand (Adjoint.adj (Changes.algebra D o)) (ρ.comp (QuotientGroup.mk' N))) :
    let B := D.changeGroup (endZero ℂ V)
    A.Deligne B (directImage B j) ∧ Subsingleton (Sheaf.H.{0} (directImage B j) 1) := by
  obtain ⟨middle, zero⟩ := A.derived_edge o D marked s a r N rels ord ρ rigid inc
  exact ⟨A.directImage_deligne _ middle, zero⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
