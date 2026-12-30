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

public import LeanK6.InvariantTensors.Contractions.FFT
public import LeanK6.InvariantTensors.Contractions.BaseField

/-!
# Lemma 5.3, integral multilinear and polynomial invariants (pp. 20–21)

Back substitution keeps the coefficients in the original DVR. Clearing a
common denominator *before* extracting the contraction coefficients then
makes the integral multilinear assertion a direct input to the polynomial
argument. Valuations are tested in the chosen algebraic closure.
-/

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.OrbitClosure
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField LeanK6.TracePairing MvPolynomial Permutation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I J : Type*} [Finite I] (d : I → ℕ) (s t : J → List I)
    {p : ℕ} [hp : Fact p.Prime]

/-- The unitriangular recurrence uses only integer multiples and sums.
It therefore works over any subring containing the matrix entries. -/
theorem back_substitution {n : ℕ} (F : Frame n) {L : Type*} [Field L]
    (R : Subring L) (a : Fin n → L) (h : ∀ b u, F.operator a b u ∈ R) :
    ∀ i, a i ∈ R := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [F.solve a i]
    refine add_mem (h _ _) (sum_mem fun j hj => ?_)
    exact mul_mem (intCast_mem R _) (ih j (Finset.mem_Iio.mp hj))

/-- Schur–Weyl and straightening, followed by back substitution over the
ring of definition. The coefficients returned here are elements of `O`. -/
theorem integral_multilinear {O : Type*} [CommRing O] (ρ : O →+* PadicAlgCl p)
    {r : ℕ} (j : Fin r → J) (T : Slice d s t j → PadicAlgCl p)
    (hi : Invariant d s t j T) (hne : T ≠ 0) (hT : ∀ u, T u ∈ ρ.range) :
    ∃ (n : ℕ) (F : Frame n) (B : Placement d s t j F) (c : Fin n → O),
      B.reordered T = F.operator (ρ ∘ c) ∧
      ∀ a : Coefficient d s t → PadicAlgCl p,
        (∑ v, T v * copies d s t a j v) = ∑ i, B.contraction a i * ρ (c i) := by
  obtain ⟨n,F,B,a,ha⟩ := (fft d s t p r j T hi).resolve_left hne
  have hr : ∀ i, ∃ z : O, ρ z = a i := by
    apply back_substitution F ρ.range a
    intro b u
    rw [← ha]
    exact hT (B.mixed (u,b))
  choose c hc using hr
  have he : B.reordered T = F.operator (ρ ∘ c) := by
    rw [show (⇑ρ ∘ c) = a from funext hc,ha]
  exact ⟨n,F,B,c,he,fun x => B.evaluate x T _ he⟩

variable {K : Type*} [Field K] [Algebra (Padic p) K]
    (ι : K →ₐ[Padic p] PadicAlgCl p) (a : Coefficient d s t → PadicAlgCl p)

/-- The integral multilinear assertion applied on one ordered list of summands.
The matching may permute ports only within a single color. -/
theorem integral_block (links : Diagrams d s t p a) {r : ℕ} (j : Fin r → J)
    (T : Slice d s t j → PadicAlgCl p)
    (hi : Invariant d s t j T)
    (hT : ∀ u, T u ∈ (ι.toRingHom.comp (baseRing ι).subtype).range) :
    (∑ v, T v * copies d s t a j v) ∈ integers p := by
  by_cases ht : T = 0
  · simp [ht]
  obtain ⟨n,F,B,c,_,he⟩ := integral_multilinear d s t _ j T hi ht hT
  rw [he a]
  refine sum_mem fun i _ => mul_mem ?_ (into_integers ι (c i)).property
  exact (integral_iff p _).mpr ((local_iff p _).mpr (links r j n F B i))

/-- Clearing a power of the rational prime, including the zero coefficient. -/
theorem clearing (p : ℕ) [hp : Fact p.Prime] (e : ℕ) (x : PadicAlgCl p) :
    (p : PadicAlgCl p)^e * x ∈ integers p ↔ AtLeast (finiteValue p) (-(e : ℝ)) x := by
  rw [integral_iff,local_iff]
  by_cases hx : x = 0
  · simp [hx,AtLeast]
  have hn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hv := finiteValue_normalized p
  rw [AtLeast,AtLeast,or_iff_right (mul_ne_zero (pow_ne_zero e hn) hx),or_iff_right hx,
    hv.mul _ _ (pow_ne_zero e hn) hx,hv.pow hn,finiteValue_prime,mul_one]
  constructor <;> intro h <;> linarith

variable [Fintype J]

omit [Finite I] in
/-- The digit-sum estimate gives a single integral multiple of the polarized
form, independent of the ordered summands and of the multi-index. Since the
denominators are rational integers, the entries remain defined over `K`. -/
theorem cleared_entries {r : ℕ} (P : MvPolynomial (Coefficient d s t) (baseRing ι))
    (j : Fin r → J) (v : Slice d s t j) :
    let e := Fintype.card (Coefficient d s t) * (Nat.log p r + 1)
    (p : PadicAlgCl p)^e * piece d s t (MvPolynomial.map (into_integers ι) P) j v ∈
      (ι.toRingHom.comp (baseRing ι).subtype).range := by
  let e := Fintype.card (Coefficient d s t) * (Nat.log p r + 1)
  let Q := MvPolynomial.map (into_integers ι) P
  let w := Polar.hist (together d s t j v)
  let z := (p : K)^e * ((P.coeff w : K) / (Nat.multinomial Finset.univ w : K))
  have he : ι z = (p : PadicAlgCl p)^e * piece d s t Q j v := by
    simp only [z,Q,w,map_mul,map_pow,map_div₀,map_natCast,piece,Function.comp_apply,
      Polar.polar,coeff_map]
    rfl
  have hz : z ∈ baseRing ι := by
    change ι z ∈ integers p
    rw [he,clearing]
    exact (piece_entry d s t Q j v).lower (finiteValue_normalized p)
  exact ⟨⟨z,hz⟩,he⟩

theorem polar_block_bound (links : Diagrams d s t p a)
    {r : ℕ} (P : MvPolynomial (Coefficient d s t) (baseRing ι))
    (hd : P.IsHomogeneous r) (hi : Fixed (action p d s t) (MvPolynomial.map (into_integers ι) P))
    (j : Fin r → J) :
    AtLeast (finiteValue p)
      (-((Fintype.card (Coefficient d s t) * (Nat.log p r + 1) : ℕ) : ℝ))
      (∑ v, piece d s t (MvPolynomial.map (into_integers ι) P) j v * copies d s t a j v) := by
  let e := Fintype.card (Coefficient d s t) * (Nat.log p r + 1)
  let c := (p : PadicAlgCl p)^e
  let Q := MvPolynomial.map (into_integers ι) P
  have hscale : Invariant d s t j (fun v => c * piece d s t Q j v) := by
    intro g u
    simp only [mul_assoc,← Finset.mul_sum]
    rw [invariant_piece d s t Q (hd.map _) hi j g u]
  apply (clearing p e _).mp
  simpa only [c,Q,Finset.mul_sum,mul_assoc] using
    integral_block d s t ι a links j _ hscale (cleared_entries d s t ι P j)

theorem homogeneous_bound (links : Diagrams d s t p a)
    {r : ℕ} (P : MvPolynomial (Coefficient d s t) (baseRing ι))
    (hd : P.IsHomogeneous r) (hi : Fixed (action p d s t) (MvPolynomial.map (into_integers ι) P)) :
    AtLeast (finiteValue p)
      (-((Fintype.card (Coefficient d s t) * (Nat.log p r + 1) : ℕ) : ℝ))
      (atTuple p a (MvPolynomial.map (into_integers ι) P)) := by
  rw [assemble d s t a _ (hd.map _)]
  apply Finset.sum_induction _ (AtLeast (finiteValue p) _) (finiteValue_nonarch p _) (Or.inl rfl)
  exact fun j _ => polar_block_bound d s t ι a links P hd hi j

/-- Apply the homogeneous estimate to a power of degree `m * r`. If the value of `P` had
negative valuation, the linear loss would exceed the logarithmic bound. -/
theorem homogeneous_integral (links : Diagrams d s t p a)
    {r : ℕ} (P : MvPolynomial (Coefficient d s t) (baseRing ι))
    (hd : P.IsHomogeneous r) (hi : Fixed (action p d s t) (MvPolynomial.map (into_integers ι) P)) :
    AtLeast (finiteValue p) 0 (atTuple p a (MvPolynomial.map (into_integers ι) P)) := by
  by_cases hz : atTuple p a (MvPolynomial.map (into_integers ι) P) = 0
  · exact Or.inl hz
  right
  by_contra! hx
  obtain ⟨m,hm,hl⟩ := beats_log hp.out (Fintype.card (Coefficient d s t)) r (neg_pos.mpr hx)
  have hP : Fixed (action p d s t) (MvPolynomial.map (into_integers ι) (P^m)) := by
    rw [map_pow]
    exact fun g => by rw [map_pow,hi g]
  have hv := homogeneous_bound d s t ι a links _ (hd.pow m) hP
  rw [map_pow,map_pow,mul_comm r m] at hv
  have hu := hv.resolve_left (pow_ne_zero _ hz)
  rw [(finiteValue_normalized p).pow hz] at hu
  rw [mul_neg] at hl
  linarith

/-- Reassemble the invariant polynomial from its homogeneous pieces. -/
theorem all_invariants (links : Diagrams d s t p a)
    (P : MvPolynomial (Coefficient d s t) (baseRing ι))
    (hi : Fixed (action p d s t) (MvPolynomial.map (into_integers ι) P)) :
    AtLeast (finiteValue p) 0 (atTuple p a (MvPolynomial.map (into_integers ι) P)) := by
  rw [← sum_homogeneousComponent P,map_sum,map_sum]
  apply Finset.sum_induction _ (AtLeast (finiteValue p) 0) (finiteValue_nonarch p 0) (Or.inl rfl)
  intro m _
  apply homogeneous_integral d s t ι a links _ (homogeneousComponent_isHomogeneous m P)
  have he : MvPolynomial.map (into_integers ι) (homogeneousComponent m P) =
      homogeneousComponent m (MvPolynomial.map (into_integers ι) P) := by
    ext w
    rw [coeff_map,coeff_homogeneousComponent,coeff_homogeneousComponent,coeff_map]
    split_ifs <;> simp
  rw [he]
  exact fixed_piece p d s t hi m

end LeanK6.Divisibility.OrbitClosure
