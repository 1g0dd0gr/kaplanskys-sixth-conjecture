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

public import LeanK6.Rigidity.ResolutionOfPairs.AffineCharts
public import LeanK6.Rigidity.ResolutionOfPairs.SchemePoints
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section

/-!
# Comparing projective chart coordinates on overlaps

Two affine charts of a separated scheme agree at a point if their two
generic maps and the point factor compatibly through a common affine
domain. For projective charts the common domain is localization at the
other pivot. The same argument treats the original affine open.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {k K B T L I : Type} [Field k] [Field K] [CommRing B] [CommRing T] [CommRing L]
    [Algebra k K] [Algebra k B] [Algebra k T] {Z : Scheme.{0}}

omit [Algebra k K] in
set_option backward.isDefEq.respectTransparency false in
theorem compare_by_dense_point
    (π : Z ⟶ Spec (CommRingCat.of k)) [IsSeparated π]
    (j : Spec (CommRingCat.of B) ⟶ Z) (ι : Spec (CommRingCat.of T) ⟶ Z)
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (hι : ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k T)))
    (ρ : B →+* K) (σ : T →+* K)
    (hg : Spec.map (CommRingCat.ofHom ρ) ≫ j = Spec.map (CommRingCat.ofHom σ) ≫ ι)
    (u : B →+* k) (v : T →+* k)
    (f : B →+* L) (g : T →+* L) (e : L →+* K) (w : L →+* k)
    (he : Function.Injective e) (hbase : f.comp (algebraMap k B) = g.comp (algebraMap k T))
    (hρ : e.comp f = ρ) (hσ : e.comp g = σ)
    (hu : w.comp f = u) (hv : w.comp g = v) :
    Spec.map (CommRingCat.ofHom u) ≫ j = Spec.map (CommRingCat.ofHom v) ≫ ι := by
  have : IsReduced L := isReduced_of_injective e he
  have : IsDominant (Spec.map (CommRingCat.ofHom e)) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical e).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot e).mp he]
    exact bot_le
  have h : Spec.map (CommRingCat.ofHom f) ≫ j = Spec.map (CommRingCat.ofHom g) ≫ ι := by
    refine ext_of_isDominant_of_isSeparated π ?_ (Spec.map (CommRingCat.ofHom e)) ?_
    · rw [Category.assoc, Category.assoc, hj, hι, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hbase]
    · rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hρ, hσ]
      exact hg
  rw [← hu, ← hv, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, h]

variable (b : I → B) (i : I)

def ratiosInLocalization (l : I) : Localization.Away (b i) :=
  Localization.mk (b l) ⟨b i,Submonoid.mem_powers _⟩

theorem eval_localized_ratios (ρ : B →+* K)
    (hρ : ∀ c : k, ρ (algebraMap k B c) = algebraMap k K c) (hn : ρ (b i) ≠ 0)
    (p : MvPolynomial I k) :
    evalLocalization ρ hn (aeval (ratiosInLocalization b i) p) =
      aeval (fun l => ρ (b l) / ρ (b i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply k B (Localization.Away (b i)),
      evalLocalization, IsLocalization.Away.lift_eq, hρ]
  | add a c ha hc => rw [map_add, map_add, map_add, ha, hc]
  | mul_X p l hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X, ratiosInLocalization,
      evalLocalization_mk]

theorem compare_on_pivot
    (π : Z ⟶ Spec (CommRingCat.of k)) [IsSeparated π] (H : Ideal (MvPolynomial I k))
    (j : Spec (CommRingCat.of B) ⟶ Z)
    (ι : Spec (CommRingCat.of (MvPolynomial I k ⧸ H)) ⟶ Z)
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (hι : ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial I k ⧸ H))))
    (ρ : B →+* K) (σ : (MvPolynomial I k ⧸ H) →+* K)
    (hg : Spec.map (CommRingCat.ofHom ρ) ≫ j = Spec.map (CommRingCat.ofHom σ) ≫ ι)
    (hρ : ∀ c : k, ρ (algebraMap k B c) = algebraMap k K c)
    (hρi : Function.Injective ρ) (hn : ρ (b i) ≠ 0)
    (hσ : ∀ p, σ (Ideal.Quotient.mk H p) = aeval (fun l => ρ (b l) / ρ (b i)) p)
    (u : B →+* k) (hu : ∀ c : k, u (algebraMap k B c) = c) (hn' : u (b i) ≠ 0)
    (v : (MvPolynomial I k ⧸ H) →+* k)
    (hv : ∀ p, v (Ideal.Quotient.mk H p) = eval (fun l => u (b l) / u (b i)) p) :
    Spec.map (CommRingCat.ofHom u) ≫ j = Spec.map (CommRingCat.ofHom v) ≫ ι := by
  let R := Localization.Away (b i)
  let t : MvPolynomial I k →+* R := (aeval (ratiosInLocalization b i)).toRingHom
  have hinj := evalLocalization_injective ρ hn hρi
  have hK (p : MvPolynomial I k) :
      evalLocalization ρ hn (t p) = σ (Ideal.Quotient.mk H p) :=
    (eval_localized_ratios b i ρ hρ hn p).trans (hσ p).symm
  let g := Ideal.Quotient.lift H t (by
    intro p hp
    apply hinj
    rw [hK, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero])
  refine compare_by_dense_point π j ι hj hι ρ σ hg u v (algebraMap B R) g
    (evalLocalization ρ hn) (evalLocalization u hn') hinj ?_ ?_ ?_ ?_ ?_
  · ext c
    change algebraMap B R (algebraMap k B c) = aeval (ratiosInLocalization b i) (C c)
    rw [← IsScalarTower.algebraMap_apply k B R, aeval_C]
  · apply RingHom.ext
    intro c
    exact IsLocalization.Away.lift_eq (S := R) (b i) hn.isUnit c
  · apply RingHom.ext
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hK p
  · apply RingHom.ext
    intro c
    exact IsLocalization.Away.lift_eq (S := R) (b i) hn'.isUnit c
  · apply RingHom.ext
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (eval_localized_ratios b i u hu hn' p).trans (hv p).symm

end ResolutionCharts
end
