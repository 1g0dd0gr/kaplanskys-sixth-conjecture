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

public import LeanK6.Rigidity.Cohomology.DirectImage
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Unshifted sheaf complexes. Local exactness in the form used by the
normal crossing calculation gives a quasi-isomorphism in Mathlib's
abelian category of sheaves.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

variable {X : Type u} [TopologicalSpace X]


theorem epi_of_lifts {F G : Sh X} (f : F ⟶ G)
    (h : ∀ U : Opens X, ∀ s : Sec G U, ∀ x ∈ U,
      ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U, ∃ t : Sec F V, f.hom.app (op V) t = res G e s) :
    Epi f := by
  apply (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} f).mp
  change TopCat.Presheaf.IsLocallySurjective (X := TopCat.of X) f.hom
  apply (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) f.hom).mpr
  intro U s x hx
  obtain ⟨V, hv, e, t, ht⟩ := h U s x hx
  exact ⟨V, e, ⟨t, ht⟩, hv⟩

theorem mono_of_sections {F G : Sh X} (f : F ⟶ G)
    (h : ∀ U : Opens X, Function.Injective (f.hom.app (op U))) :
    Mono f := by
  constructor
  intro T a b e
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro t
  apply h U.unop
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app U) e) t

theorem exact_of_local (S : ShortComplex (Sh X))
    (H : ∀ U : Opens X, ∀ t : Sec S.X₂ U, S.g.hom.app (op U) t = 0 →
      ∀ x ∈ U, ∃ V : Opens X, x ∈ V ∧ ∃ h : V ≤ U,
        ∃ s : Sec S.X₁ V, S.f.hom.app (op V) s = res S.X₂ h t) :
    S.Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  apply epi_of_lifts
  intro U s x hx
  let t := (kernel.ι S.g).hom.app (op U) s
  have ht : S.g.hom.app (op U) t = 0 :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => k.hom.app (op U)) (kernel.condition S.g)) s
  obtain ⟨V, hy, h, v, hv⟩ := H U t ht x hx
  refine ⟨V, hy, h, v, ?_⟩
  apply mono_sections (kernel.ι S.g) V
  rw [← res_map]
  have e := kernel.lift_ι S.g S.f S.zero
  exact (ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op V)) e) v).trans hv

section Complex

variable {C : Type*} [Category C] [Abelian C]
variable (A : C) (B : ℕ → C) (d : ∀ n : ℕ, B n ⟶ B (n + 1))
  (sq : ∀ n : ℕ, d n ≫ d (n + 1) = 0)
  (ι : A ⟶ B 0) (hι : ι ≫ d 0 = 0)

@[simp] theorem of_differential (n : ℕ) :
    (CochainComplex.of B d sq).d n (n+1) = d n :=
  CochainComplex.of_d B d n

@[simp] theorem of_differential_zero : (CochainComplex.of B d sq).d 0 1 = d 0 :=
  CochainComplex.of_d B d 0

def augment : (CochainComplex.single₀ C).obj A ⟶ CochainComplex.of B d sq :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨ι, by rw [of_differential_zero]; exact hι⟩

theorem augment_zero : (augment A B d sq ι hι).f 0 = ι :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := CochainComplex.of B d sq) ι
    (by rw [of_differential_zero]; exact hι)

theorem augment_quasiIso (mono : Mono ι)
    (at_zero : (ShortComplex.mk ι (d 0) hι).Exact)
    (positive : ∀ n, (ShortComplex.mk (d n) (d (n + 1)) (sq n)).Exact) :
    QuasiIso (augment A B d sq ι hι) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr ⟨at_zero, mono⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [augment]; exact (augment_zero A B d sq ι hι).symm)
        (by simp; exact (CochainComplex.of_d B d 0).symm)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
      dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
      simp only [CochainComplex.of_d]
      exact positive n
    · apply CochainComplex.exactAt_succ_single_obj

end Complex


end LeanK6.PeriodMaps.Sphere.Geo.Derived
