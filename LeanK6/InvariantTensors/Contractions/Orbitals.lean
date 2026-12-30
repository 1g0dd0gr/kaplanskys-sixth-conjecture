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

public import LeanK6.InvariantTensors.Contractions.Grid
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The integral power action detects all orbitals

For two words we count each ordered pair of letters separately in each
color. Equality of these histograms gives a simultaneous permutation of
the words by matching the fibers. The orbital matrices of the symmetric
groups are exactly the coefficients of the generic tensor power.
-/
noncomputable section
namespace LeanK6.IntegralTensors
namespace Permutation.Frame
open MvPolynomial

variable {n : ℕ} (F : Frame n) {K : Type*} [Field K]

abbrev Shuffles := ∀ c : Fin F.factors, Equiv.Perm (Fin (F.size c))

def shuffle (σ : F.Shuffles) (x : F.Word) : F.Word :=
  fun c => Retained.act (σ c) (x c)

theorem shuffle_one (x : F.Word) : F.shuffle 1 x = x := rfl
theorem shuffle_mul (σ τ : F.Shuffles) (x : F.Word) :
    F.shuffle (σ * τ) x = F.shuffle σ (F.shuffle τ x) := rfl

theorem shuffle_inj (σ : F.Shuffles) : Function.Injective (F.shuffle σ) := by
  intro x y h
  simpa only [← shuffle_mul, inv_mul_cancel,shuffle_one] using congrArg (F.shuffle σ⁻¹) h

def shuffler (K : Type*) [Field K] : F.Shuffles →* Matrix F.Word F.Word K where
  toFun σ := Matrix.of fun x y => if F.shuffle σ y = x then 1 else 0
  map_one' := by ext x y; simp [Matrix.one_apply,shuffle_one,eq_comm]
  map_mul' := by
    intro σ τ
    ext x y
    simp [Matrix.mul_apply,mul_ite,shuffle_mul]

def pairCounts (x y : F.Word) : F.Cell →₀ ℕ :=
  ∑ c, ∑ i, Finsupp.single ⟨c,x c i,y c i⟩ 1

theorem pairCounts_apply (x y : F.Word) (c : Fin F.factors)
    (z : Fin (F.rank c) × Fin (F.rank c)) :
    F.pairCounts x y ⟨c,z⟩ = Fintype.card {i // (x c i,y c i) = z} := by
  simp only [pairCounts,sum_apply,Finsupp.single_apply]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [Finset.sum_boole,Fintype.card_subtype,eq_comm (a := z)]
  · intro d _ h
    simp [h,Ne.symm h]

theorem same_pairCounts {x y a b : F.Word} (h : F.pairCounts x y = F.pairCounts a b) :
    ∃ σ : F.Shuffles, F.shuffle σ x = a ∧ F.shuffle σ y = b := by
  let e (c : Fin F.factors) (z : Fin (F.rank c) × Fin (F.rank c)) :
      {i // (x c i,y c i) = z} ≃ {i // (a c i,b c i) = z} :=
    Fintype.equivOfCardEq (by rw [← pairCounts_apply,← pairCounts_apply,h])
  let σ (c : Fin F.factors) : Equiv.Perm (Fin (F.size c)) :=
    Equiv.ofFiberEquiv (f := fun i => (x c i,y c i)) (g := fun i => (a c i,b c i)) (e c)
  have he (c : Fin F.factors) (i : Fin (F.size c)) :
      (x c ((σ c).symm i),y c ((σ c).symm i)) = (a c i,b c i) := by
    have hh : (a c (σ c ((σ c).symm i)),b c (σ c ((σ c).symm i))) =
        (x c ((σ c).symm i),y c ((σ c).symm i)) :=
      Equiv.ofFiberEquiv_map (f := fun i => (x c i,y c i)) (g := fun i => (a c i,b c i))
        (e c) ((σ c).symm i)
    simpa only [Equiv.apply_symm_apply] using hh.symm
  exact ⟨σ,funext fun c => funext fun i => congrArg Prod.fst (he c i),
    funext fun c => funext fun i => congrArg Prod.snd (he c i)⟩

def orbital (K : Type*) [Field K] (m : F.Cell →₀ ℕ) : Matrix F.Word F.Word K :=
  Matrix.of fun x y => if F.pairCounts x y = m then 1 else 0

theorem eval_entry (v : F.Cell → K) (x y : F.Word) (a : K) :
    eval v (monomial (F.pairCounts x y) a) = a * F.powers (F.array v) x y := by
  rw [pairCounts,monomial_sum_index]
  simp only [monomial_sum_one,map_mul,map_prod,eval_C,← X_pow_eq_monomial,pow_one,eval_X]
  rfl

/-- Compare the coefficients of a polynomial identity on an infinite box. -/
theorem orbitals_of_grid (M : Matrix F.Word F.Word K)
    (box : F.Cell → Set K) (hi : ∀ i, (box i).Infinite)
    (h : ∀ v ∈ Set.pi .univ box, Commute M (F.powers (F.array v)))
    (m : F.Cell →₀ ℕ) : Commute M (F.orbital K m) := by
  unfold Commute SemiconjBy
  ext x y
  have he : (∑ z, monomial (F.pairCounts z y) (M x z)) =
      ∑ z, monomial (F.pairCounts x z) (M z y) := by
    apply funext_set box hi
    intro v hv
    have hv' := congrArg (fun A => A x y) (h v hv).eq
    simp only [Matrix.mul_apply] at hv'
    simp only [map_sum,eval_entry,hv']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hc := congrArg (fun P => P.coeff m) he
  simpa only [coeff_sum,coeff_monomial,eq_comm (a := m),Matrix.mul_apply,orbital,Matrix.of_apply,
    mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul] using hc

theorem equivariant_entry (A : Matrix F.Word F.Word K)
    (h : ∀ σ : F.Shuffles, Commute A (F.shuffler K σ))
    (σ : F.Shuffles) (x y : F.Word) : A (F.shuffle σ x) (F.shuffle σ y) = A x y := by
  have he := congrArg (fun M => M (F.shuffle σ x) y) (h σ).eq
  simp only [shuffler,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.mul_apply,Matrix.of_apply,
    (shuffle_inj F σ).eq_iff,ite_mul,mul_ite,mul_one,one_mul,mul_zero,zero_mul] at he
  simpa using he

theorem orbital_decomposition (A : Matrix F.Word F.Word K)
    (h : ∀ σ : F.Shuffles, Commute A (F.shuffler K σ)) :
    ∃ (s : Finset (F.Cell →₀ ℕ)) (f : (F.Cell →₀ ℕ) → K), A = ∑ m ∈ s, f m • F.orbital K m := by
  let u (p : F.Word × F.Word) := F.pairCounts p.1 p.2
  let a (p : F.Word × F.Word) := A p.1 p.2
  have ha : Function.FactorsThrough a u := by
    intro l r h'
    obtain ⟨σ,hx,hy⟩ := F.same_pairCounts (x := l.1) (y := l.2) (a := r.1) (b := r.2) h'
    exact (F.equivariant_entry A h σ l.1 l.2).symm.trans (congrArg₂ A hx hy)
  refine ⟨Finset.univ.image u,Function.extend u a 0,?_⟩
  ext x y
  have hm : F.pairCounts x y ∈ Finset.univ.image u :=
    Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,orbital,Matrix.of_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,ite_eq_left hm]
  exact (ha.extend_apply 0 (x,y)).symm

theorem bicommutant_of_grid (M : Matrix F.Word F.Word K)
    (box : F.Cell → Set K) (hi : ∀ i, (box i).Infinite)
    (h : ∀ v ∈ Set.pi .univ box, Commute M (F.powers (F.array v)))
    (A : Matrix F.Word F.Word K) (ha : ∀ σ : F.Shuffles, Commute A (F.shuffler K σ)) :
    Commute M A := by
  obtain ⟨s,f,rfl⟩ := F.orbital_decomposition A ha
  unfold Commute SemiconjBy
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, (F.orbitals_of_grid M box hi h m).eq]

end Permutation.Frame

namespace Orbit.Placement
open LeanK6.GroundField Permutation

variable {I J : Type*} {d : I → ℕ} {s t : J → List I} {r n : ℕ}
  {j : Fin r → J} {F : Frame n} {p : ℕ} [Fact p.Prime]

theorem bicommutant (B : Placement d s t j F)
    {T : Slice d s t j → PadicAlgCl p} (h : Invariant d s t j T)
    (A : Matrix F.Word F.Word (PadicAlgCl p))
    (ha : ∀ σ : F.Shuffles, Commute A (F.shuffler (PadicAlgCl p) σ)) :
    Commute (B.reordered T) A := by
  apply F.bicommutant_of_grid _ (grid p) (grid_infinite p) _ A ha
  intro v hv
  obtain ⟨g,hg⟩ := B.grid_gauge p _ hv
  rw [← hg]
  exact B.commutes h g

end Orbit.Placement
end LeanK6.IntegralTensors
