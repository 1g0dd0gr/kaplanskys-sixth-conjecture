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

public import Hironaka.Algebra.Local.QuotientParameters
public import Hironaka.Algebra.Local.RegularSystem
public import LeanK6.Rigidity.ResolutionOfPairs.LocalCharts

@[expose] public section

/-!
# Normal crossings in an arbitrary affine presentation

At a closed point of a smooth scheme an arbitrary polynomial presentation is
a regular quotient of a regular local ring. We calculate the number of local
equations by the dimension formula and lift both the equations and the axes.
-/

noncomputable section
namespace ResolutionCharts

open MvPolynomial IsLocalRing

theorem equations_of_regular_quotient {S T : Type} [CommRing S] [CommRing T]
    [IsRegularLocalRing S] [IsRegularLocalRing T] (τ : S →+* T) (hτ : Function.Surjective τ)
    {n m : ℕ} (hn : ringKrullDim S = n) (hm : ringKrullDim T = m) :
    ∃ (r : ℕ) (F : Fin r → S), Ideal.span (Set.range F) = RingHom.ker τ ∧ n = r + m := by
  let e := RingHom.quotientKerEquivOfSurjective hτ
  have : IsRegularLocalRing (S ⧸ RingHom.ker τ) := IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨d,r,f,hc,hd,hf,hker⟩ :=
    IsRegularLocalRing.exists_span_eq_maximalIdeal_and_eq_span_image_lt (RingHom.ker τ)
  refine ⟨r,fun i => f (Fin.castLE hc i),?_,?_⟩
  · rw [hker]
    congr 1
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Fin.castLE hc i, i.isLt, rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i.val, hi⟩, congrArg f (Fin.ext rfl)⟩
  · have h := ringKrullDim_quotient_span_image_lt f hf hd hc
    rw [← hker, ringKrullDim_eq_of_ringEquiv e, hm, hn, add_comm] at h
    exact_mod_cast h.symm

variable {I k B : Type} [Field k] [Fintype I] [CommRing B]

theorem polynomialSNCAt_of_parameters
    (φ : MvPolynomial I k →+* B) (hφ : Function.Surjective φ)
    (a : MvPolynomial I k) {m : ℕ}
    (h : ∀ q : PrimeSpectrum B, IsClosed ({q} : Set (PrimeSpectrum B)) →
      let T := Localization.AtPrime q.asIdeal
      IsRegularLocalRing T ∧ ringKrullDim T = m ∧
        ∃ (z : Fin m → T) (s : Finset (Fin m)),
          Ideal.span (Set.range z) = maximalIdeal T ∧
          (Ideal.span {algebraMap B T (φ a)}).radical =
            (Ideal.span {∏ i ∈ s, z i}).radical)
    (x : I → k) (hx : x ∈ zeroLocus k (RingHom.ker φ)) :
    PolynomialSNCAt (RingHom.ker φ) a m x := by
  obtain ⟨q,hq,τ,hτ,hker,hcomm⟩ := point_localization φ hφ x hx
  obtain ⟨hreg,hdim,z,s,hz,ha⟩ := h q hq
  have := pointRing_regular x
  have hdim' := point_dimension x
  obtain ⟨r,F,hF,hcard⟩ := equations_of_regular_quotient τ hτ hdim' hdim
  apply polynomialSNCAt_of_local _ _ _ τ hτ hker F z hF hz hcard s
  rw [hcomm]
  exact ha

end ResolutionCharts
end
