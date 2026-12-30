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

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace LeanK6.SphereDescent

/-- A normalized linear projection is multiplicative on elements that are scalars
modulo the extension of a square-zero ideal. This lets us descend a lift to the base. -/
private theorem project_lift {k B R D : Type} [Field k] [CommRing B] [CommRing R] [CommRing D]
    [Algebra k B] [Algebra k R] [Algebra k D] [Algebra R D] [IsScalarTower k R D]
    (I : Ideal R) (hJ : (I.map (algebraMap R D)) ^ 2 = ⊥)
    (π : D →ₗ[R] R) (hπ : π 1 = 1) (b : B →ₐ[k] R ⧸ I) (f : B →ₐ[k] D)
    (hf : ∀ x r, Ideal.Quotient.mk I r = b x →
      f x - algebraMap R D r ∈ I.map (algebraMap R D)) :
    ∃ g : B →ₐ[k] R, (Ideal.Quotient.mkₐ k I).comp g = b := by
  have hlin (r : R) (z : D) : π (algebraMap R D r * z) = r * π z := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hscalar (r : R) : π (algebraMap R D r) = r := by
    simpa only [hπ, mul_one] using hlin r 1
  have hmem : (I.map (algebraMap R D)).restrictScalars R ≤ Submodule.comap π I := by
    rw [← Ideal.smul_top_eq_map]
    refine Submodule.smul_le.mpr ?_
    intro r hr z _
    rw [Submodule.mem_comap, map_smul, smul_eq_mul]
    exact I.mul_mem_right _ hr
  have hred (x : B) : Ideal.Quotient.mk I (π (f x)) = b x := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (b x)
    have hm : π (f x - algebraMap R D r) ∈ I := hmem (hf x r hr)
    rwa [map_sub, hscalar, ← Ideal.Quotient.eq, hr] at hm
  have hmul (x y : B) : π (f x * f y) = π (f x) * π (f y) := by
    have h := Ideal.mul_mem_mul (hf x _ (hred x)) (hf y _ (hred y))
    rw [← pow_two, hJ, Ideal.mem_bot, mul_sub, sub_eq_zero] at h
    apply sub_eq_zero.mp
    calc
      π (f x * f y) - π (f x) * π (f y) =
          π ((f x - algebraMap R D (π (f x))) * f y) := by rw [sub_mul, map_sub, hlin]
      _ = π ((f x - algebraMap R D (π (f x))) * algebraMap R D (π (f y))) := by rw [h]
      _ = 0 := by rw [mul_comm, hlin, map_sub, hscalar, sub_self, mul_zero]
  let g : B →ₐ[k] R :=
    { toFun := fun x => π (f x)
      map_one' := by rw [map_one, hπ]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y => by rw [map_add, map_add]
      map_mul' := fun x y => by rw [map_mul, hmul]
      commutes' := fun c => by rw [f.commutes, IsScalarTower.algebraMap_apply k R D, hscalar] }
  exact ⟨g, AlgHom.ext hred⟩

/-- Formal smoothness descends along adjoining a root of a monic polynomial
of positive degree. -/
theorem smooth_of_adjoinRoot {k B : Type} [Field k] [CommRing B] [Algebra k B]
    (q : B[X]) (mon : q.Monic) (pos : 0 < q.natDegree)
    (sm : Algebra.FormallySmooth k (AdjoinRoot q)) : Algebra.FormallySmooth k B := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro R _ _ I hI b
  -- Lift the coefficients before adjoining the root.
  have hl : q.map b.toRingHom ∈ lifts (Ideal.Quotient.mk I) :=
    (lifts_iff_coeff_lifts _).mpr fun _ => Ideal.Quotient.mk_surjective _
  obtain ⟨p, hp, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic hl (mon.map _)
  obtain ⟨π, hπ⟩ : ∃ π : AdjoinRoot p →ₗ[R] R, π 1 = 1 := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact ⟨0, Subsingleton.elim _ _⟩
    haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by
      intro e
      rw [e, pow_two, Ideal.mul_top] at hI
      exact top_ne_bot hI)
    let e := AdjoinRoot.powerBasis' hmon
    let i : Fin e.dim := ⟨0, by
      change 0 < p.natDegree
      rwa [hdeg, mon.natDegree_map]⟩
    have hi : e.basis i = 1 := by rw [e.basis_eq_pow, show i.val = 0 from rfl, pow_zero]
    refine ⟨e.basis.coord i, ?_⟩
    rw [e.basis.coord_apply, ← hi, e.basis.repr_self_apply, ite_eq_left rfl]
  -- In the quotient by the extended ideal, the new root satisfies the original relation.
  let J := I.map (algebraMap R (AdjoinRoot p))
  have hJ : J ^ 2 = ⊥ := by
    unfold J
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  let a : R ⧸ I →ₐ[k] AdjoinRoot p ⧸ J :=
    Ideal.quotientMapₐ J (IsScalarTower.toAlgHom k R (AdjoinRoot p))
      (fun _ hx => Ideal.mem_map_of_mem (algebraMap R (AdjoinRoot p)) hx)
  let u := a.comp b
  let z := Ideal.Quotient.mk J (AdjoinRoot.root p)
  have hz : q.eval₂ u.toRingHom z = 0 := by
    change q.eval₂ (a.toRingHom.comp b.toRingHom) z = 0
    rw [← eval₂_map, ← hp, eval₂_map]
    change p.eval₂ ((Ideal.Quotient.mk J).comp (AdjoinRoot.of p))
      (Ideal.Quotient.mk J (AdjoinRoot.root p)) = 0
    rw [← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  let g : AdjoinRoot q →ₐ[k] AdjoinRoot p ⧸ J :=
    { AdjoinRoot.lift u.toRingHom z hz with
      commutes' := fun c => (AdjoinRoot.lift_of (x := algebraMap k B c) hz).trans (u.commutes c) }
  obtain ⟨F, hF⟩ := Algebra.FormallySmooth.comp_surjective k (AdjoinRoot q) J hJ g
  let f := F.comp (IsScalarTower.toAlgHom k B (AdjoinRoot q))
  apply project_lift I hJ π hπ b f
  intro x r hr
  apply Ideal.Quotient.eq.mp
  have hx : Ideal.Quotient.mk J (f x) = a (b x) :=
    (AlgHom.congr_fun hF (AdjoinRoot.of q x)).trans (AdjoinRoot.lift_of hz)
  rw [hx, ← hr]
  rfl

end LeanK6.SphereDescent
