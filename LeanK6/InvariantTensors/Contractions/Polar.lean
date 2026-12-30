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

public import LeanK6.InvariantTensors.Contractions.Action
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Exact polarization by counting ordered tensors

The multinomial denominator is obtained by comparing coefficients in two expansions of
the same power of a sum of variables. The polynomial is defined over the valuation
ring. Polarization takes place in the field.
-/
noncomputable section
namespace LeanK6.IntegralTensors.Polar
open LeanK6.GroundField LeanK6.TracePairing Orbit MvPolynomial
variable {σ : Type*} [Fintype σ] {r : ℕ} {K : Type*} [CommSemiring K]

def hist (w : Fin r → σ) : σ →₀ ℕ := ∑ i, Finsupp.single (w i) 1

omit [Fintype σ] in
theorem length_hist (w : Fin r → σ) : (hist w).degree = r := by
  simp only [hist,Finsupp.degree_eq_weight_one,map_sum]
  simp [← Finsupp.degree_eq_weight_one]

theorem mon (a : σ → ℕ) :
    (∏ i, (X i : MvPolynomial σ K)^a i) =
      monomial (Finsupp.equivFunOnFinite.symm a) 1 := by
  have hh : (∑ i, Finsupp.single i (a i)) = Finsupp.equivFunOnFinite.symm a := by
    classical
    ext j
    simp [Finsupp.single_apply]
  rw [← hh,monomial_sum_one]
  simp only [X_pow_eq_monomial]

omit [Fintype σ] in
theorem mon_word (w : Fin r → σ) :
    (∏ i, (X (w i) : MvPolynomial σ K)) = monomial (hist w) 1 := by
  rw [hist,monomial_sum_one]
  rfl

theorem ordered_sum :
    (∑ i, (X i : MvPolynomial σ ℕ))^r =
      ∑ w : Fin r → σ, monomial (hist w) 1 := by
  have h := Fintype.prod_sum (κ := fun _ : Fin r => σ)
    (fun _ i => (X i : MvPolynomial σ ℕ))
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mon_word] using h

theorem ordered_card [DecidableEq σ] (a : σ →₀ ℕ) (ha : a.degree = r) :
    (Finset.univ.filter fun w : Fin r → σ => hist w = a).card =
      Nat.multinomial Finset.univ a := by
  have hm : (⇑a) ∈ Finset.univ.piAntidiag r :=
    Finset.mem_piAntidiag.mpr ⟨by rwa [← Finsupp.degree_eq_sum],fun _ _ => Finset.mem_univ _⟩
  calc
    _ = ((∑ i, (X i : MvPolynomial σ ℕ))^r).coeff a := by
      rw [ordered_sum,coeff_sum]
      simp only [coeff_monomial,eq_comm (a := a),← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
        Nat.cast_id]
    _ = _ := by
      rw [Finset.sum_pow_eq_sum_piAntidiag,coeff_sum,Finset.sum_eq_single_of_mem _ hm]
      · rw [mon,Finsupp.equivFunOnFinite_symm_coe,← map_natCast (C : ℕ →+* MvPolynomial σ ℕ),
          C_mul_monomial,mul_one,coeff_monomial,ite_eq_left rfl]
        rfl
      · intro b _ hb
        have hne : Finsupp.equivFunOnFinite.symm b ≠ a :=
          fun h => hb (congrArg DFunLike.coe h)
        rw [mon,← map_natCast (C : ℕ →+* MvPolynomial σ ℕ),
          C_mul_monomial,mul_one,coeff_monomial,ite_eq_right hne.symm]

theorem multinom_list (a : σ → ℕ) :
    let L := (Finset.univ : Finset σ).toList.map a
    L.length = Fintype.card σ ∧ L.sum = ∑ i, a i ∧ multinom L = Nat.multinomial Finset.univ a := by
  classical
  intro L
  have hs : L.sum = ∑ i, a i := by
    simpa only [Finset.toList_toFinset] using
      (List.sum_toFinset a (Finset.nodup_toList (Finset.univ : Finset σ))).symm
  have hp : (L.map Nat.factorial).prod = ∏ i, (a i).factorial := by
    simpa only [L,List.map_map,Finset.toList_toFinset,Function.comp_def] using
      (List.prod_toFinset (fun i => (a i).factorial)
        (Finset.nodup_toList (Finset.univ : Finset σ))).symm
  refine ⟨by simp [L],hs,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i (_ : i ∈ (Finset.univ : Finset σ)) =>
    Nat.factorial_pos (a i))
  rw [Nat.multinomial_spec,← hp,mul_comm,multinom_factorial,hs]

def diagonal (T : (Fin r → σ) → K) : MvPolynomial σ K :=
  ∑ w, monomial (hist w) (T w)

theorem diagonal_eq (T : (Fin r → σ) → K) :
    diagonal T = ∑ w, C (T w) * ∏ i, X (w i) := by
  simp only [diagonal,mon_word,C_mul_monomial,mul_one]

theorem coefficient (T : (Fin r → σ) → K) (a : σ →₀ ℕ) (b : K)
    (hb : ∀ w, hist w = a → T w = b) :
    (diagonal T).coeff a = if a.degree = r then (Nat.multinomial Finset.univ a : K) * b else 0 := by
  classical
  rw [diagonal,coeff_sum]
  simp only [coeff_monomial,eq_comm (a := a),← Finset.sum_filter]
  split
  next h =>
    rw [Finset.sum_congr rfl (g := fun _ => b)
      (fun w hw => hb w (Finset.mem_filter.mp hw).2),Finset.sum_const,ordered_card _ h,nsmul_eq_mul]
  next h =>
    apply Finset.sum_eq_zero
    intro w hw
    exact (h ((Finset.mem_filter.mp hw).2 ▸ length_hist w)).elim

def Symmetric (T : (Fin r → σ) → K) :=
  ∀ (w : Fin r → σ) (e : Equiv.Perm (Fin r)), T (w ∘ e) = T w

omit [Fintype σ] [CommSemiring K] in
theorem Symmetric.eq {T : (Fin r → σ) → K} (h : Symmetric T)
    {v w : Fin r → σ} (he : hist v = hist w) : T v = T w := by
  classical
  have hc (i : σ) : Fintype.card {j // v j = i} = Fintype.card {j // w j = i} := by
    have hi := DFunLike.congr_fun he i
    simpa only [Fintype.card_subtype,hist,Finsupp.finsetSum_apply,eq_comm (a := i),Finsupp.single_apply,
      ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using hi
  let e (i) := Fintype.equivOfCardEq (hc i)
  have hw : w ∘ Equiv.ofFiberEquiv e = v := funext (Equiv.ofFiberEquiv_map e)
  exact hw ▸ h w (Equiv.ofFiberEquiv e)

variable {L : Type*} [Field L] [CharZero L]

def polar (P : MvPolynomial σ L) (w : Fin r → σ) : L :=
  P.coeff (hist w) / (Nat.multinomial Finset.univ (hist w) : L)

omit [CharZero L] in
theorem polar_symmetric (P : MvPolynomial σ L) : Symmetric (r := r) (polar P) := by
  intro w e
  have he : hist (w ∘ e) = hist w := Equiv.sum_comp e (fun j => Finsupp.single (w j) (1 : ℕ))
  rw [polar,he,polar]

theorem unique {T : (Fin r → σ) → L} (h : Symmetric T) :
    polar (diagonal T) = T := by
  funext w
  rw [polar,coefficient T _ (T w) (fun _ he => h.eq he),ite_eq_left (length_hist w)]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne')

theorem polar_diagonal {P : MvPolynomial σ L} (h : P.IsHomogeneous r) :
    diagonal (r := r) (polar P) = P := by
  ext a
  rw [coefficient _ a (P.coeff a / (Nat.multinomial Finset.univ a : L))
    (by intro w hw; rw [polar,hw])]
  split
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne')
  next hn => exact (h.coeff_eq_zero hn).symm

variable {p : ℕ} [Fact p.Prime]

theorem polar_entry (P : Ambient p σ) (w : Fin r → σ) :
    PolarEntry (finiteValue p) (Fintype.card σ) r
      (polar (P.map (integers p).subtype) w) := by
  obtain ⟨hlen,hsum,hm⟩ := multinom_list (σ := σ) (hist w)
  refine ⟨_,hlen.le,hsum.le.trans ?_,?_⟩
  · rw [← Finsupp.degree_eq_sum,length_hist]
  · rw [hm,polar,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'),
      coeff_map]
    exact (local_iff p _).mp ((integral_iff p _).mp (P.coeff (hist w)).property)

/-- Pull back a multilinear tensor on a coordinate space. -/
def pull (M : σ → σ → K) (T : (Fin r → σ) → K) (w : Fin r → σ) :=
  ∑ u, T u * ∏ i, M (u i) (w i)

def substitute (M : σ → σ → K) : MvPolynomial σ K →+* MvPolynomial σ K :=
  eval₂Hom C (fun u => ∑ w, C (M u w) * X w)

theorem Symmetric.pullback {T : (Fin r → σ) → K} (h : Symmetric T) (M : σ → σ → K) :
    Symmetric (pull M T) := by
  intro w e
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl σ)) _ _ (fun u => ?_)
  change T u * ∏ i, M (u i) (w i) = T (u ∘ e) * ∏ i, M (u (e i)) (w (e i))
  rw [h u e,Equiv.prod_comp e (fun i => M (u i) (w i))]

theorem pull_diagonal (M : σ → σ → K) (T : (Fin r → σ) → K) :
    diagonal (pull M T) = substitute M (diagonal T) := by
  simp only [diagonal_eq,pull,map_sum,map_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [substitute,eval₂Hom_C,map_prod,eval₂Hom_X',Fintype.prod_sum,Finset.mul_sum,
    Finset.prod_mul_distrib,mul_assoc]

theorem polar_invariant (P : MvPolynomial σ L) (h : P.IsHomogeneous r)
    (M : σ → σ → L) (hP : substitute M P = P) :
    pull M (r := r) (polar P) = polar P := by
  have hu := unique ((polar_symmetric (r := r) P).pullback M)
  rw [pull_diagonal,polar_diagonal h,hP] at hu
  exact hu.symm

theorem diagonal_value (P : Ambient p σ) (h : P.IsHomogeneous r) (a : σ → PadicAlgCl p) :
    atTuple p a P = ∑ w : Fin r → σ,
      polar (P.map (integers p).subtype) w * ∏ i, a (w i) := by
  change eval₂ (integers p).subtype a P = _
  conv_lhs => rw [← eval_map,← polar_diagonal (h.map (integers p).subtype),diagonal_eq]
  simp only [map_sum,map_mul,eval_C,map_prod,eval_X]

end LeanK6.IntegralTensors.Polar
