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

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Specializing an entire finitely generated matrix group

The polynomial equalities include every relation on signed words,
the matrix-unit expansions, and each prescribed algebraic trace.
The same specialization preserves all three, even when there are
infinitely many relations. -/
noncomputable section
namespace LeanK6.GroundField
open MvPolynomial
theorem polynomialSpecialization (F L : Type*) [Field F] [Field L]
    [Algebra F L] [IsAlgClosed L]
    {K σ : Type*} [Field K] [Algebra F K] [Finite σ] (x : σ → K) :
    ∃ y : σ → L, ∀ p q : MvPolynomial σ F,
      aeval x p = aeval x q → aeval y p = aeval y q := by
  let I : Ideal (MvPolynomial σ F) := vanishingIdeal F {x}
  have hI : I.IsPrime := by
    unfold I
    infer_instance
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal I hI.ne_top
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hm
  refine ⟨y, ?_⟩
  intro p q h
  have hpq : p - q ∈ I := by
    apply (mem_vanishingIdeal_singleton_iff x (p - q)).mpr
    rw [map_sub, h, sub_self]
  have hd := hle hpq
  rw [hy, mem_vanishingIdeal_singleton_iff, map_sub, sub_eq_zero] at hd
  exact hd

end LeanK6.GroundField
namespace LeanK6.SphereModel
open Module
open scoped Matrix Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 4100
set_option synthInstance.maxHeartbeats 120000

variable {G : Type} [Group G]

def signed {ι : Type*} (v : ι → G) : ι ⊕ ι → G :=
  Sum.elim v (fun a => (v a)⁻¹)

def word {S M : Type*} [Monoid M] (v : S → M) (p : List S) : M :=
  (p.map v).prod

@[simp] theorem word_nil {S M : Type*} [Monoid M] (v : S → M) :
    word v [] = 1 := rfl

@[simp] theorem word_single {S M : Type*} [Monoid M] (v : S → M) (i : S) :
    word v [i] = v i := by simp [word]

theorem word_append {S M : Type*} [Monoid M] (v : S → M) (a b : List S) :
    word v (a ++ b) = word v a * word v b := by simp [word,List.prod_append]

theorem word_hom {S M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (v : S → M) (p : List S) : f (word v p) = word (f ∘ v) p := by
  induction p with
  | nil => simp
  | cons a p ih => simp [word,Function.comp_def] at ih ⊢; rw [ih]

theorem signed_inverse {ι : Type*} (v : ι → G) (w : List (ι ⊕ ι)) :
    word (signed v) (w.reverse.map Sum.swap) = (word (signed v) w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.reverse_cons,List.map_append,word_append,ih]
    cases a <;> simp [word,signed,mul_inv_rev]

theorem signed_surj {ι : Type*} (v : ι → G) (h : Subgroup.closure (Set.range v) = ⊤) :
    Function.Surjective (word (signed v)) := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range v) := by simp [h]
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact ⟨[Sum.inl i],by simp [signed]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y hx hy ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    exact ⟨a++b,by rw [word_append,ha,hb]⟩
  | inv x hx ix =>
    obtain ⟨a,ha⟩ := ix
    exact ⟨a.reverse.map Sum.swap,by rw [signed_inverse,ha]⟩

theorem trace_integral {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) ℂ) (h : IsIntegral ℤ B) :
    IsIntegral ℤ (Matrix.trace B) := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro z hz
  have zr := Polynomial.isRoot_of_mem_roots hz
  obtain ⟨p,hp,ev⟩ := h
  let q := p.map (algebraMap ℤ ℂ)
  have qa : Polynomial.aeval B q = 0 := by
    rwa [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
  have hsp := spectrum.subset_polynomial_aeval B q
    (Set.mem_image_of_mem _ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr zr))
  rw [qa, spectrum.zero_eq, Set.mem_singleton_iff] at hsp
  exact ⟨p,hp,by simpa only [q, Polynomial.eval_map] using hsp⟩

open MvPolynomial
open IntermediateField

abbrev Entries (S I : Type*) (n : ℕ) := (S × Fin n × Fin n) ⊕ (Fin n × Fin n × I)

def readMatrix {S I K : Type*} [Zero K] {n : ℕ}
    (y : Entries S I n → K) (t : S) : Matrix (Fin n) (Fin n) K :=
  fun i j => y (.inl (t,i,j))

def linearProbe {S I K : Type*} [Fintype I] [CommRing K] {n : ℕ}
    (y : Entries S I n → K) (w : I → List S) (i j : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  ∑ t : I, y (.inr (i,j,t)) • word (readMatrix y) (w t)

theorem map_word {S K L : Type*} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (a : S → Matrix (Fin n) (Fin n) K) (p : List S) :
    (word a p).map f = word (fun i => (a i).map f) p :=
  word_hom f.mapMatrix.toMonoidHom a p

theorem probe_map {S I K L : Type*} [Fintype I] [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (y : Entries S I n → K) (w : I → List S) (i j : Fin n) :
    (linearProbe y w i j).map f = linearProbe (f ∘ y) w i j := by
  change f.mapMatrix (linearProbe y w i j) = _
  simp only [linearProbe, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (y (Sum.inr (i,j,a)) • word (readMatrix y) (w a)).map f = _
  ext r s
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Function.comp_apply]
  congr 1
  exact congrArg (fun m : Matrix (Fin n) (Fin n) L => m r s)
    (map_word f (readMatrix y) (w a))

theorem span_units {K : Type*} [Field K] {n : ℕ}
    (B : G → Matrix (Fin n) (Fin n) K) (h : ∀ i j,
      Matrix.single i j 1 ∈ Submodule.span K (Set.range B)) :
    Submodule.span K (Set.range B) = ⊤ := by
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  have e : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : K) := by
    ext r s
    by_cases ri : r = i <;> by_cases sj : s = j <;> simp [Matrix.single,ri,sj]
  rw [e]
  exact Submodule.smul_mem _ _ (h i j)

theorem matrices_from_words {S I : Type*} [Finite S] [Fintype I] {n : ℕ}
    (A : G →* Matrix (Fin n) (Fin n) ℂ) (f : S → G)
    (onto : Function.Surjective (word f))
    (w : I → List S) (c : Fin n → Fin n → I → ℂ)
    (probe : ∀ i j, (∑ t, c i j t • A (word f (w t))) = Matrix.single i j 1)
    (tr : ∀ g, IsAlgebraic ℚ (Matrix.trace (A g))) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (j : F →+* ℂ)
      (B : G →* Matrix (Fin n) (Fin n) F),
      (∀ g, j (Matrix.trace (B g)) = Matrix.trace (A g)) ∧
      Submodule.span F (Set.range B) = ⊤ ∧
      Submodule.span ℂ (Set.range fun g => (B g).map j) = ⊤ := by
  classical
  let Q := algebraicClosure ℚ ℂ
  letI : IsAlgClosed Q := IsAlgClosure.isAlgClosed ℚ
  let R := MvPolynomial (Entries S I n) Q
  let z : Entries S I n → ℂ :=
    Sum.elim (fun a => A (f a.1) a.2.1 a.2.2) (fun a => c a.1 a.2.1 a.2.2)
  obtain ⟨y,good⟩ := GroundField.polynomialSpecialization Q Q z
  let F := IntermediateField.adjoin ℚ (Set.range y)
  haveI : Finite (Set.range y) := Set.finite_range y
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
  letI : NumberField F := ⟨⟩
  let yF : Entries S I n → F := fun a => ⟨y a,subset_adjoin ℚ _ (Set.mem_range_self a)⟩
  let inc : F →+* Q := F.val.toRingHom
  let j : F →+* ℂ := (algebraMap Q ℂ).comp inc
  let ev (t : List S) : Matrix (Fin n) (Fin n) R := word (readMatrix (X : Entries S I n → R)) t
  let ez : R →+* ℂ := (aeval z).toRingHom
  let ey : R →+* Q := (aeval y).toRingHom
  have zX : (ez ∘ (X : Entries S I n → R)) = z := by
    funext a
    exact MvPolynomial.aeval_X z a
  have yX : (ey ∘ (X : Entries S I n → R)) = y := by
    funext a
    exact MvPolynomial.aeval_X y a
  let A₁ (t : List S) : Matrix (Fin n) (Fin n) Q := word (readMatrix y) t
  let A₂ (t : List S) : Matrix (Fin n) (Fin n) F := word (readMatrix yF) t
  have evZ (t : List S) : (ev t).map (aeval z) = A (word f t) := by
    change (word (readMatrix (X : Entries S I n → R)) t).map (aeval z) = _
    change (word (readMatrix (X : Entries S I n → R)) t).map ez = _
    rw [map_word ez,word_hom A f t]
    exact congrArg (fun v => word v t) (by
      funext a i k
      change (aeval z) (X (Sum.inl (a,i,k)) : R) = A (f a) i k
      rw [MvPolynomial.aeval_X]
      rfl)
  have evY (t : List S) : (ev t).map (aeval y) = A₁ t := by
    change (word (readMatrix (X : Entries S I n → R)) t).map ey = _
    rw [map_word ey]
    exact congrArg (fun v => word v t) (by
      funext a i k
      change (aeval y) (X (Sum.inl (a,i,k)) : R) = _
      rw [MvPolynomial.aeval_X]
      rfl)
  have inc₂ (t : List S) : (A₂ t).map inc = A₁ t := by
    change (word (readMatrix yF) t).map inc = _
    rw [map_word]
    rfl
  have injM : Function.Injective (fun M : Matrix (Fin n) (Fin n) F => M.map inc) := by
    intro U V h
    apply Matrix.ext
    intro i k
    exact inc.injective (congrArg (fun M : Matrix (Fin n) (Fin n) Q => M i k) h)
  have eqW (s t : List S) (h : word f s = word f t) : A₂ s = A₂ t := by
    apply injM
    change (A₂ s).map inc = (A₂ t).map inc
    rw [inc₂,inc₂,←evY,←evY]
    apply Matrix.ext
    intro i k
    apply good
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i k) ((evZ s).trans ((congrArg A h).trans (evZ t).symm))
  let pick (g : G) : List S := (onto g).choose
  have pk (g : G) : word f (pick g) = g := (onto g).choose_spec
  let B : G →* Matrix (Fin n) (Fin n) F :=
    { toFun := fun g => A₂ (pick g)
      map_one' := (eqW (pick 1) [] (by simp [pk])).trans rfl
      map_mul' := fun g h => (eqW (pick (g*h)) (pick g ++ pick h)
        (by rw [pk,word_append,pk,pk])).trans (word_append _ _ _) }
  have Bw (t : List S) : B (word f t) = A₂ t := eqW _ t (pk _)
  have trace_eq (g : G) : j (Matrix.trace (B g)) = Matrix.trace (A g) := by
    let ξ : Q := ⟨_, (mem_algebraicClosure_iff').mpr (tr g).isIntegral⟩
    have act (t : List S) : inc (Matrix.trace (A₂ t)) = Matrix.trace (A₁ t) := by
      rw [AddMonoidHom.map_trace,inc₂]
    change (algebraMap Q ℂ) (inc (Matrix.trace (A₂ (pick g)))) = _
    rw [act,←evY,←AddMonoidHom.map_trace]
    have ee : aeval y (Matrix.trace (ev (pick g))) = aeval y (C ξ) := by
      apply good
      rw [MvPolynomial.aeval_C,AddMonoidHom.map_trace,evZ,pk]
      rfl
    rw [ee,MvPolynomial.aeval_C]
    rfl
  have cp (i k : Fin n) :
      linearProbe yF w i k = Matrix.single i k 1 := by
    apply injM
    change (linearProbe yF w i k).map inc = (Matrix.single i k (1:F)).map inc
    rw [probe_map]
    change linearProbe y w i k = (Matrix.single i k (1:F)).map inc
    have pZ : (linearProbe (X : Entries S I n → R) w i k).map (aeval z) =
        (Matrix.single i k (1:R)).map (aeval z) := by
      change (linearProbe (X : Entries S I n → R) w i k).map ez =
        (Matrix.single i k (1:R)).map ez
      rw [probe_map ez,zX]
      calc
        linearProbe z w i k = ∑ t, c i k t • A (word f (w t)) := by
          apply Finset.sum_congr rfl
          intro t _
          exact congrArg (fun P : Matrix (Fin n) (Fin n) ℂ => c i k t • P)
            (word_hom A f (w t)).symm
        _ = Matrix.single i k 1 := probe i k
        _ = _ := by simp
    have pY : (linearProbe (X : Entries S I n → R) w i k).map (aeval y) =
        (Matrix.single i k (1:R)).map (aeval y) := by
      apply Matrix.ext
      intro a b
      apply good
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) pZ
    change (linearProbe (X : Entries S I n → R) w i k).map ey =
      (Matrix.single i k (1:R)).map ey at pY
    rw [probe_map ey,yX] at pY
    simpa using pY
  refine ⟨F,inferInstance,inferInstance,j,B,trace_eq,span_units B ?_,span_units _ ?_⟩
  · intro i k
    rw [←cp i k]
    apply Submodule.sum_mem
    intro t _
    have zt : A₂ (w t) ∈ Submodule.span F (Set.range B) := by
      rw [← Bw]
      exact Submodule.subset_span (Set.mem_range_self _)
    exact Submodule.smul_mem _ (yF (.inr (i,k,t))) zt
  · intro i k
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) F => M.map j) (cp i k)
    change (linearProbe yF w i k).map j = (Matrix.single i k (1:F)).map j at h
    rw [probe_map] at h
    have h' : Matrix.single i k (1:ℂ) = linearProbe (j ∘ yF) w i k := by simpa using h.symm
    rw [h']
    apply Submodule.sum_mem
    intro t _
    change (j ∘ yF) (.inr (i,k,t)) • word (fun t => (readMatrix yF t).map j) (w t) ∈
      Submodule.span ℂ (Set.range fun g => (B g).map j)
    rw [← map_word]
    change (j ∘ yF) (.inr (i,k,t)) • (A₂ (w t)).map j ∈
      Submodule.span ℂ (Set.range fun g => (B g).map j)
    rw [← Bw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

end LeanK6.SphereModel
end
