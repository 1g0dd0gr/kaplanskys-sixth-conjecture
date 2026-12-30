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

public import LeanK6.ColoredSpheres.BarComplex.Local
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.2: the regular trace along a composition series

The trace of a finite-dimensional module is computed along a composition
series. Every simple factor is the column module of one matrix block of the
semisimple quotient, so the trace is a sum of the ordinary block traces with
nonnegative integral multiplicities. For the regular module every block
occurs, and hence each multiplicity is positive.
-/
noncomputable section
open Module
namespace LeanK6.ColoredSpheres.Composition

variable {k : Type*} [Field k]

/-- The trace is additive along a stable subspace. -/
theorem trace_extension {M N Q : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup Q] [Module k Q] [Module.Finite k M] [Module.Finite k N] [Module.Finite k Q]
    (i : N →ₗ[k] M) (q : M →ₗ[k] Q) (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : ∀ x, q x = 0 ↔ ∃ y, i y = x) (f : End k M) (g : End k N) (h : End k Q)
    (hg : ∀ x, f (i x) = i (g x)) (hh : ∀ x, q (f x) = h (q x)) :
    LinearMap.trace k M f = LinearMap.trace k N g + LinearMap.trace k Q h := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hs' (x : Q) : q (s x) = x := LinearMap.congr_fun hs x
  have hp' (x : N) : p (i x) = x := LinearMap.congr_fun hp x
  let r : M →ₗ[k] N := p.comp (LinearMap.id - s.comp q)
  have hr (x : M) : i (r x) = x - s (q x) := by
    obtain ⟨y,hy⟩ := (he (x - s (q x))).mp (by rw [map_sub,hs',sub_self])
    change i (p (x - s (q x))) = _
    rw [← hy,hp']
  have hsum : f = (f.comp i).comp r + (f.comp s).comp q := by
    ext x
    simp only [LinearMap.add_apply,LinearMap.comp_apply,hr,← map_add,sub_add_cancel]
  have h₁ : r.comp (f.comp i) = g := by
    ext x
    apply hi
    have hz : q (i (g x)) = 0 := (he _).mpr ⟨_,rfl⟩
    change i (r (f (i x))) = _
    rw [hg,hr,hz,map_zero,sub_zero]
  have h₂ : q.comp (f.comp s) = h := by
    ext x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hh,hs']
  conv_lhs => rw [hsum]
  rw [map_add,LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' q (f.comp s),h₁,h₂]

variable {A : Type*} [Ring A] [Algebra k A] {n : ℕ} {d : Fin n → ℕ}
  (P : A →ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

/-- A simple module is the column module of one of the matrix blocks. -/
theorem simple_column (hP : Function.Surjective P) (hk : ∀ a, P a = 0 → a ∈ Ring.jacobson A)
    {V : Type*} [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [IsSimpleModule A V] :
    ∃ (i : Fin n) (f : (Fin (d i) → k) ≃ₗ[k] V), ∀ a x, a • f x = f ((P a i).mulVec x) := by
  classical
  obtain ⟨L,hL⟩ := P.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
  have hL' (x) : P (L x) = x := LinearMap.congr_fun hL x
  have kill (a : A) (ha : P a = 0) (v : V) : a • v = 0 := by
    have h := Ring.jacobson_smul_top_le (R:=A) (M:=V)
      (Submodule.smul_mem_smul (hk a ha) (Submodule.mem_top (x:=v)))
    rw [IsSemisimpleModule.jacobson_eq_bot] at h
    exact h
  have same (a b : A) (h : P a = P b) (v : V) : a • v = b • v := by
    apply sub_eq_zero.mp
    rw [← sub_smul]
    exact kill _ (by rw [map_sub,h,sub_self]) v
  haveI := IsSimpleModule.nontrivial A V
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  let col (i : Fin n) (a : Fin (d i)) : (Fin (d i) → k) →ₗ[k] V :=
    { toFun := fun x => L (Pi.single i (Matrix.vecMulVec x (Pi.single a 1))) • v
      map_add' := by
        intro x y
        rw [Matrix.add_vecMulVec,Pi.single_add,map_add,add_smul]
      map_smul' := by
        intro c x
        rw [Matrix.smul_vecMulVec,Pi.single_smul,map_smul,smul_assoc,RingHom.id_apply] }
  have act (i a c x) : c • col i a x = col i a ((P c i).mulVec x) := by
    change c • (L _ • v) = L _ • v
    rw [← mul_smul]
    apply same
    rw [map_mul,hL',hL']
    ext j : 1
    by_cases hj : j = i
    · subst j
      rw [Pi.mul_apply,Pi.single_eq_same,Pi.single_eq_same,Matrix.mul_vecMulVec]
    · rw [Pi.mul_apply,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,mul_zero]
  obtain ⟨i,a,ha⟩ : ∃ i a, col i a (Pi.single a 1) ≠ 0 := by
    by_contra! h
    apply hv
    rw [← one_smul A v]
    rw [same 1 (∑ i, ∑ a, L (Pi.single i (Matrix.vecMulVec (Pi.single a 1) (Pi.single a 1)))) ?_ v]
    · simp only [Finset.sum_smul]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => h i a
    · simp only [map_sum,map_one,hL']
      ext j x y
      simp only [Finset.sum_apply,Matrix.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [Matrix.vecMulVec_apply,Pi.single_apply,Matrix.one_apply]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb.symm]
      · simp
  let U : Submodule A V :=
    { (LinearMap.range (col i a)).toAddSubmonoid with
      smul_mem' := by
        rintro c _ ⟨x,rfl⟩
        exact ⟨_,(act i a c x).symm⟩ }
  have hU : U = ⊤ := (eq_bot_or_eq_top U).resolve_left fun h => by
    have hm : col i a (Pi.single a 1) ∈ U := ⟨_,rfl⟩
    rw [h] at hm
    exact ha hm
  have onto : Function.Surjective (col i a) := fun x => by
    have hm : x ∈ U := by rw [hU]; trivial
    exact hm
  have inj : Function.Injective (col i a) := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x hx => ?_
    change x = 0
    ext b
    by_contra hb
    have h := act i a (L (Pi.single i (Matrix.vecMulVec (Pi.single a 1) (Pi.single b 1)))) x
    rw [LinearMap.mem_ker.mp hx,smul_zero,hL',Pi.single_eq_same] at h
    have he : (Matrix.vecMulVec (Pi.single a (1:k)) (Pi.single b 1)).mulVec x =
        x b • Pi.single a (1:k) := by
      rw [Matrix.vecMulVec_mulVec]
      simp
    rw [he,map_smul] at h
    exact (smul_ne_zero hb ha) h.symm
  exact ⟨i,LinearEquiv.ofBijective _ ⟨inj,onto⟩,act i a⟩

/-- The trace along a composition series. The second assertion says that
the blocks which do not occur do not contribute to the action, up to
nilpotents. -/
theorem trace_series (hP : Function.Surjective P) (hk : ∀ a, P a = 0 → a ∈ Ring.jacobson A)
    {M : Type*} [AddCommGroup M] [Module A M] (h : IsFiniteLength A M) :
    ∀ [Module k M] [IsScalarTower k A M] [Module.Finite k M], ∃ m : Fin n → ℕ,
      (∀ a, LinearMap.trace k M (Algebra.lsmul k k M a) = ∑ i, (m i : k) * (P a i).trace) ∧
      ∀ a, (∀ i, m i ≠ 0 → P a i = 0) → ∃ r : ℕ, ∀ x : M, a^r • x = 0 := by
  classical
  induction h with
  | of_subsingleton =>
    intro _ _ _
    refine ⟨0,?_,fun _ _ => ⟨0,fun _ => Subsingleton.elim _ _⟩⟩
    intro a
    rw [Subsingleton.elim (Algebra.lsmul k k _ a) 0]
    simp
  | @of_simple_quotient M _ _ N _ _ ih =>
    intro _ _ _
    haveI : Module.Finite k N := Module.Finite.of_injective
      (N.subtype.restrictScalars k) N.subtype_injective
    haveI : Module.Finite k (M ⧸ N) := Module.Finite.of_surjective
      (N.mkQ.restrictScalars k) N.mkQ_surjective
    obtain ⟨m,hm,hn⟩ := ih
    obtain ⟨i,f,hf⟩ := simple_column P hP hk (V:=M ⧸ N)
    refine ⟨m + Pi.single i 1,?_,?_⟩
    · intro a
      rw [trace_extension (N.subtype.restrictScalars k) (N.mkQ.restrictScalars k)
        N.subtype_injective N.mkQ_surjective (fun x => ?_) (Algebra.lsmul k k M a)
        (Algebra.lsmul k k N a) (Algebra.lsmul k k (M ⧸ N) a) (fun _ => rfl) (fun _ => rfl),hm]
      · have he : Algebra.lsmul k k (M ⧸ N) a = f.conj (P a i).mulVecLin := by
          ext x
          obtain ⟨x,rfl⟩ := f.surjective x
          rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply,Matrix.mulVecLin_apply]
          exact hf a x
        rw [he,LinearMap.trace_conj',Matrix.trace_mulVecLin_eq]
        simp only [Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
      · change N.mkQ x = 0 ↔ _
        rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
    · intro a ha
      obtain ⟨r,hr⟩ := hn a (fun j hj => ha j (by simp only [Pi.add_apply]; omega))
      refine ⟨r+1,fun x => ?_⟩
      have hx : a • x ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_smul]
        obtain ⟨y,hy⟩ := f.surjective (Submodule.Quotient.mk x)
        rw [← hy,hf,ha i (by simp),Matrix.zero_mulVec,map_zero]
      rw [pow_succ,mul_smul]
      exact congrArg Subtype.val (hr ⟨_,hx⟩)

/-- In the regular module each simple block of the semisimple quotient
occurs with a positive multiplicity. -/
theorem regular_multiplicities (k : Type*) [Field k] [IsAlgClosed k] (A : Type*) [Ring A]
    [Algebra k A] [Module.Finite k A] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (P : A →ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)
      (m : Fin n → ℕ), Function.Surjective P ∧ (∀ a, P a = 0 ↔ a ∈ Ring.jacobson A) ∧
      (∀ i, 0 < m i) ∧ ∀ a, reg k A a = ∑ i, (m i : k) * (P a i).trace := by
  classical
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  let q := Ideal.Quotient.mkₐ k (Ring.jacobson A)
  haveI : Module.Finite k (A ⧸ Ring.jacobson A) :=
    Module.Finite.of_surjective q.toLinearMap (Ideal.Quotient.mkₐ_surjective k _)
  haveI : IsSemisimpleRing (A ⧸ Ring.jacobson A) := IsSemiprimaryRing.isSemisimpleRing
  obtain ⟨n,d,hd,⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (A ⧸ Ring.jacobson A)
  let P := e.toAlgHom.comp q
  have hP : Function.Surjective P := e.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)
  have hk (a : A) : P a = 0 ↔ a ∈ Ring.jacobson A := by
    change e (q a) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨m,hm,hn⟩ := trace_series P hP (fun a => (hk a).mp)
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨(IsNoetherianRing.of_finite k A : IsNoetherianRing A),(inferInstance : IsArtinian A A)⟩)
  refine ⟨n,d,P,m,hP,hk,fun i => Nat.pos_of_ne_zero fun hi => ?_,hm⟩
  obtain ⟨a,ha⟩ := hP (Pi.single i 1)
  obtain ⟨r,hr⟩ := hn a fun j hj => by
    rw [ha,Pi.single_eq_of_ne]
    rintro rfl
    exact hj hi
  have h := congrArg (fun z => P z i) (hr 1)
  haveI := hd i
  simp only [smul_eq_mul,mul_one,map_pow,Pi.pow_apply,ha,Pi.single_eq_same,one_pow,
    map_zero,Pi.zero_apply] at h
  exact one_ne_zero h

end LeanK6.ColoredSpheres.Composition
