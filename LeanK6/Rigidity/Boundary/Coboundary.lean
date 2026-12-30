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

public import LeanK6.Rigidity.Boundary.Pentagon
public import LeanK6.Rigidity.Boundary.Inertia

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

namespace LeanK6.Divisibility.BoundaryRigidity
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.TraceBounds.AntipodeTrace
open DiskBraids DiskBraids.Cable Harmonic Unpack
open LeanK6.Statements.Boundary
open scoped unitInterval TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] [Fintype ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} {M : TwistedSpheres h r} (sem : Semisimple (u.T.comp D.disk))
  (K : RealChambers M) (μ : Integral ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
  (hC : ∀ i, (C i).act T.curl = 1)

local notation "B" => DiskAlg C T
local notation "τ" => diskAct C T
local notation "α" => tally p
local notation "A₅" => multiAction C T 4
local notation "F₅" => chamber C T
local notation "q₄" => Selection.take (Selection.words C T 3) α
local notation "q₅" => Selection.take (Selection.words C T 4) α
local notation "f₊" => nonemptyPart C T
local notation "N₄" => normalize4 τ μ f₊
local notation "D₀" => interval₀ D sem K μ
local notation "D₄" => Selection.normalized C T α μ D₀
local notation "ξ" => Form.read D₄ standard
local notation "q₃" => Selection.take (Selection.words C T 2) α

section Constant

omit [Fintype ι] in
/-- Pairing with a flat vector gives a trivial coefficient class. Here
its vanishing comes from the coarse Riemann sphere and finite inertia. -/
theorem label_zero {z : Payload ℂ B 3} (h : Canonical.labelGerm D₀ u r z) :
    Form.ZeroAlong D₀ (probe z) standard := by
  obtain ⟨a,L,hL⟩ := h
  have zero : cls a.scalar = 0 := (line_h1 r).elim _ _
  rw [zero,map_zero] at hL
  intro t i hi
  filter_upwards [hL t i t hi (Set.mem_univ _)] with s hs
  exact hs.trans (sub_self 0)

theorem unit_labels_of_degree
    (ds : Selection.DegreeSlice C T α u D₀ r) : ∀ e a b c : DiskAlg C T, e ∈ invSpace τ → a ∈ invSpace τ →
    b ∈ invSpace τ → c ∈ invSpace τ → ξ (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) = 0 := by
  have kills : Submodule.span ℂ {z : Payload ℂ B 3 | Canonical.labelGerm D₀ u r z} ≤ Atlas.zeroOn D₀ standard := by
    apply Submodule.span_le.mpr
    intro z hz
    exact label_zero D sem K μ hz
  intro e a b c he ha hb hc
  suffices f : Form.ZeroAlong D₄ (probe (word4 (k:=ℂ) e a b c)) standard from f.zero _ _ _
  apply project_zero (Unpack.project D₀ q₄) N₄
  rw [normalize4_inv τ μ f₊ (nonemptyPart_equiv C T) he ha hb hc]
  apply project_zero D₀ q₄
  have tok := (Selection.projectors C T α μ).tok (f₊ e) (f₊ a) (f₊ b) (f₊ c)
    (invariant_image τ f₊ (nonemptyPart_equiv C T) he)
    (invariant_image τ f₊ (nonemptyPart_equiv C T) ha)
    (invariant_image τ f₊ (nonemptyPart_equiv C T) hb)
    (invariant_image τ f₊ (nonemptyPart_equiv C T) hc)
    (nonemptyPart_idem C T e) (nonemptyPart_idem C T a)
    (nonemptyPart_idem C T b) (nonemptyPart_idem C T c)
  exact kills (ds.labelled _ tok)

include hs hC in
theorem unit_labels [IsSemisimpleRing J] (L : ChamberLift K) : ∀ e a b c : DiskAlg C T, e ∈ invSpace τ → a ∈ invSpace τ →
    b ∈ invSpace τ → c ∈ invSpace τ → ξ (e ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) = 0 := by
  exact unit_labels_of_degree D sem K μ (degree_comparisons D sem K μ hs hC L)

end Constant

section Degree

open Selection

/-- The three-slot total degree projector commutes with averaging. -/
theorem total_three (β : ι → ℕ) :
    Equivariant (tensorAct τ 2) (tensorAct τ 2) (Selection.take (words C T 2) β) := by
  intro g x
  symm
  exact Spanned.natural (words C T 2) β (spanned_words C T 2) (words C T 2) (tensorAct τ 2 g)
    (fun t y => (applyAll_equiv τ (scale C T t) (scale_equiv C T t) 2 g y).symm) x

theorem total_boundary (β : ι → ℕ) (x : Payload ℂ B 3) :
    b₃ ℂ B (Selection.take (words C T 3) β x) = Selection.take (words C T 2) β (b₃ ℂ B x) := by
  apply Spanned.natural (words C T 3) β (spanned_words C T 3) (words C T 2) (b₃ ℂ B) _ x
  intro t y
  have eq : (b₃ ℂ B).comp (applyAll (scale C T t) 3) =
      (applyAll (scale C T t) 2).comp (b₃ ℂ B) := by
    apply ext₃
    intro e a b c
    rw [LinearMap.comp_apply,LinearMap.comp_apply,b₃_apply]
    erw [applyAll_step,applyAll_step,applyAll_step,applyAll_zero,b₃_apply]
    simp only [map_sub,map_add]
    erw [applyAll_step,applyAll_step,applyAll_zero,applyAll_step,applyAll_step,applyAll_zero,
      applyAll_step,applyAll_step,applyAll_zero,applyAll_step,applyAll_step,applyAll_zero,
      map_mul,map_mul,map_mul,map_mul]
  exact LinearMap.congr_fun eq y

theorem reading_weight (x : Payload ℂ B 3) : ξ (q₄ x) = ξ x := by
  let S := fun t : ι → ℂ => RibbonOperators.weight t α • (LinearMap.id : Module.End ℂ ℂ)
  have h (t : ι → ℂ) (y : Payload ℂ B 3) : ξ (words C T 3 t y) = S t (ξ y) := by
    have e := (Selection.normalized_homogeneous C T α μ D₀ t y).eq _ _ _ _ _ _
    exact e.trans (map_smul ξ _ _)
  exact (Spanned.natural (words C T 3) α (spanned_words C T 3) S ξ h x).trans
    (take_eq S α _ (fun _ => rfl))

end Degree

variable [Module.Finite ℂ J]

include hs hC in
theorem closed_period (L : ChamberLift K) : (ξ).comp (b₄ ℂ B) = 0 := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  obtain ⟨w,hw,-,-⟩ := Disks.lemma_4_2 D M sem (m := 3) (by omega) μ hs hC
  rw [period_reading D sem K μ hw (haar_reading D sem K μ)]
  simpa only [L.seg_eq] using (BoundaryRigidity.lemma_4_3 D sem K μ hs hC hw L).2.1

variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R (DiskAlg C T)]
  [IsScalarTower ℂ R (DiskAlg C T)]
  (hR : ∀ a : R, algebraMap R (DiskAlg C T) a ∈ invSpace (diskAct C T))

include hs hR in
/-- Equation (4.4). We take a dual extension on the indicated homogeneous
component, average it, and extend by zero on all the other components. -/
theorem coboundary_of_period
    (high : ∀ z : Chains ℂ B 3, concentrated C T α z →
      tens ℂ B (differential ℂ B 3) z = 0 → Covered ℂ B R z)
    (ds : Selection.DegreeSlice C T α u D₀ r) (closed : (ξ).comp (b₄ ℂ B) = 0) :
    ∃ φ : Dual ℂ (Payload ℂ B 2), φ.comp (tensorAct τ 2 μ.e) = φ ∧ φ.comp q₃ = φ ∧
      φ.comp (b₃ ℂ B) = ξ := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  have haar := haar_reading D sem K μ
  obtain ⟨ψ,hψ,hb⟩ := period_coboundary τ μ hs (disk_compat C T) R hR (part C T α)
    (fun z hz hc => high _ ((mem_part C T α z).mp hz) hc) ξ haar
    (unit_labels_of_degree D sem K μ ds) (LinearMap.range_le_ker_iff.mpr closed)
  refine ⟨ψ.comp q₃,?_,?_,?_⟩
  · apply LinearMap.ext
    intro x
    change ψ (q₃ (tensorAct τ 2 μ.e x)) = ψ (q₃ x)
    rw [total_three (C:=C) (T:=T) α]
    exact LinearMap.congr_fun hψ _
  · apply LinearMap.ext
    intro x
    change ψ (q₃ (q₃ x)) = ψ (q₃ x)
    rw [Selection.take_eq _ _ _ (Selection.take_mem _ _ _)]
  · apply LinearMap.ext
    intro x
    change ψ (q₃ (b₃ ℂ B x)) = ξ x
    rw [← total_boundary (C:=C) (T:=T) α,hb,reading_weight D sem K μ]
    rw [← Selection.total_equiv C T α]
    exact Selection.take_mem _ _ _

include hs hC hR in
theorem coboundary
    (high : ∀ z : Chains ℂ B 3, concentrated C T α z →
      tens ℂ B (differential ℂ B 3) z = 0 → Covered ℂ B R z) (L : ChamberLift K) :
    ∃ φ : Dual ℂ (Payload ℂ B 2), φ.comp (tensorAct τ 2 μ.e) = φ ∧ φ.comp q₃ = φ ∧
      φ.comp (b₃ ℂ B) = ξ := by
  have : IsSemisimpleRing J := LeanK6.TraceBounds.semisimple_of_involutive hs
  exact coboundary_of_period D sem K μ hs R hR high (degree_comparisons D sem K μ hs hC L)
    (closed_period D sem K μ hs hC L)

end LeanK6.Divisibility.BoundaryRigidity
end
