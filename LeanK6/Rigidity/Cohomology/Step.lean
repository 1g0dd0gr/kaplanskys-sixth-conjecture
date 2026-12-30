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
public import LeanK6.Rigidity.Cohomology.Truncate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
One unshifted Deligne step in Mathlib's derived-functor model. For an
arbitrary injective resolution, push it termwise and take the smart
truncation below codimension c. Acyclicity of sufficiently small
punctured neighborhoods in the relevant degrees gives the canonical
quasi-isomorphism from the ordinary direct image.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 850
set_option maxRecDepth 5000

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (k : C(X, Y)) (hk : IsOpenEmbedding k) (F : Sh X) (I : InjectiveResolution F)

abbrev imageTerm (n : ℕ) : Sh Y := (push k).obj (I.cocomplex.X n)

abbrev imageDiff (n : ℕ) : imageTerm k F I n ⟶ imageTerm k F I (n+1) :=
  (push k).map (I.cocomplex.d n (n+1))

theorem imageComplex (n : ℕ) : imageDiff k F I n ≫ imageDiff k F I (n+1) = 0 := by
  unfold imageDiff
  rw [← Functor.map_comp, I.complex_d_comp, Functor.map_zero]

abbrev imageStart : (push k).obj F ⟶ imageTerm k F I 0 :=
  (push k).map (I.ι.f 0)

theorem imageStart_zero : imageStart k F I ≫ imageDiff k F I 0 = 0 := by
  unfold imageStart imageDiff
  rw [← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero]

theorem imageStart_exact : (ShortComplex.mk _ _ (imageStart_zero k F I)).Exact :=
  (FlabbySteps.exact_zero I).map_of_mono_of_preservesKernel (push k)
    (by dsimp; infer_instance) (by infer_instance)

include hk in
theorem image_exact (n : ℕ)
    (h : ∀ y ∉ Set.range k, ∀ U : Opens Y, y ∈ U →
      ∃ W : Opens Y, y ∈ W ∧ W ≤ U ∧ AcyclicOn F (pre k W) n) :
    (ShortComplex.mk _ _ (imageComplex k F I n)).Exact := by
  apply exact_of_local
  intro U t e y hy
  by_cases hy' : y ∈ Set.range k
  · obtain ⟨x, rfl⟩ := hy'
    obtain ⟨V, hx, hV, s, hs⟩ :=
      local_of_exact (I.exact_succ n) (pre k U) t e x hy
    have le : imageOpen k hk V ≤ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact hV hz
    have r := (pre_image_open k hk V).le
    refine ⟨imageOpen k hk V, ⟨x, hx, rfl⟩, le, res (I.cocomplex.X n) r s, ?_⟩
    change (I.cocomplex.d n (n+1)).hom.app (op (pre k (imageOpen k hk V))) _ =
      res (I.cocomplex.X (n+1)) (r.trans hV) t
    rw [← res_map, hs, res_res]
  · obtain ⟨W, hw, hW, ac⟩ := h y hy' U hy
    let r := (Opens.map (TopCat.ofHom k)).monotone hW
    refine ⟨W, hw, hW, (FlabbySteps.acyclic_injective I (pre k W) n).mp ac
      (res (I.cocomplex.X (n+1)) r t) ?_⟩
    change (I.cocomplex.d (n+1) (n+2)).hom.app (op (pre k U)) t = 0 at e
    rw [← res_map, e, map_zero]

def imageAugment : (CochainComplex.single₀ (Sh Y)).obj ((push k).obj F) ⟶
    CochainComplex.of (imageTerm k F I) (imageDiff k F I) (imageComplex k F I) :=
  augment _ _ _ _ _ (imageStart_zero k F I)

include hk in
theorem deligne_step (c : ℕ) (hc : 0 < c)
    (h : ∀ y ∉ Set.range k, ∀ U : Opens Y, y ∈ U →
      ∃ W : Opens Y, y ∈ W ∧ W ≤ U ∧ ∀ n : ℕ, n+1 < c → AcyclicOn F (pre k W) n) :
    QuasiIso (HomologicalComplex.ιTruncLE ((CochainComplex.single₀ (Sh Y)).obj ((push k).obj F)) (below c)) ∧
      QuasiIso (truncLEMap (imageAugment k F I) (below c)) := by
  refine ⟨single_quasiIso_truncated _ c hc, ?_⟩
  apply augment_quasiIso_truncated _ _ _ (imageComplex k F I)
    (imageStart k F I) (imageStart_zero k F I) c (by unfold imageStart; infer_instance)
    (imageStart_exact k F I)
  intro n hn
  apply image_exact k hk F I n
  intro y hy U hu
  obtain ⟨W, hw, hW, h⟩ := h y hy U hu
  exact ⟨W, hw, hW, h n hn⟩


theorem image_eq :
    CochainComplex.of (imageTerm k F I) (imageDiff k F I) (imageComplex k F I) =
      ((push k).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex := by
  refine HomologicalComplex.ext rfl ?_
  rintro n m (rfl : n+1 = m)
  simp only [Functor.mapHomologicalComplex_obj_d, of_differential, CochainComplex.of_d,
    eqToHom_refl, Category.comp_id, Category.id_comp, imageDiff]

/-- The canonical comparison with the termwise pushforward of an
injective resolution. Its degree-zero map is the pushed augmentation. -/
def imageUnit : (CochainComplex.single₀ (Sh Y)).obj ((push k).obj F) ⟶
    ((push k).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  imageAugment k F I ≫ eqToHom (image_eq k F I)

include hk in
theorem imageUnit_quasiIso (c : ℕ) (hc : 0 < c)
    (h : ∀ y ∉ Set.range k, ∀ U : Opens Y, y ∈ U →
      ∃ W : Opens Y, y ∈ W ∧ W ≤ U ∧ ∀ n : ℕ, n+1 < c → AcyclicOn F (pre k W) n) :
    QuasiIso (truncLEMap (imageUnit k F I) (below c)) := by
  have a := (deligne_step k hk F I c hc h).2
  rw [quasiIso_truncLEMap_iff] at a ⊢
  intro i m e
  have := a i m e
  unfold imageUnit
  infer_instance

include hk in
theorem deligne_step_standard (c : ℕ) (hc : 0 < c)
    (h : ∀ y ∉ Set.range k, ∀ U : Opens Y, y ∈ U →
      ∃ W : Opens Y, y ∈ W ∧ W ≤ U ∧ ∀ n : ℕ, n+1 < c → AcyclicOn F (pre k W) n) :
    ∃ φ : (CochainComplex.single₀ (Sh Y)).obj ((push k).obj F) ⟶
        ((push k).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex,
      QuasiIso (truncLEMap φ (below c)) := by
  exact ⟨imageUnit k F I, imageUnit_quasiIso k hk F I c hc h⟩

end LeanK6.PeriodMaps.Sphere.Geo.Derived
