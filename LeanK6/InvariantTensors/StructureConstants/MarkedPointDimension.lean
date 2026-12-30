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

public import LeanK6.InvariantTensors.StructureConstants.MarkedPointCoordinates
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
Dimension of the algebra of polynomial coordinate functions on the marked stabilizer.
The coordinate restrictions jointly separate functions, so each prime chain lies over
one of the translates.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure LeanK6.Fusion Order

private theorem dim_finite_restrictions {B A I : Type} [CommRing B] [CommRing A]
    [Finite I] [Nonempty I] (f : I → B →+* A) (hs : ∀ i, Function.Surjective (f i))
    (hj : ∀ b : B, (∀ i, f i b = 0) → b = 0) : ringKrullDim B = ringKrullDim A := by
  classical
  letI := Fintype.ofFinite I
  have hasKernel (p : PrimeSpectrum B) : ∃ i, RingHom.ker (f i) ≤ p.asIdeal := by
    by_contra! hn
    choose b hb hbp using fun i => Set.not_subset.mp
      (show ¬ (RingHom.ker (f i) : Set B) ⊆ p.asIdeal from hn i)
    have hz : ∏ i, b i = 0 := by
      apply hj
      intro i
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hb i)
    have hm : ∏ i, b i ∈ p.asIdeal.primeCompl :=
      p.asIdeal.primeCompl.prod_mem (fun i _ => hbp i)
    exact hm (hz ▸ p.asIdeal.zero_mem)
  apply le_antisymm
  · change (⨆ (l : LTSeries (PrimeSpectrum B)), (l.length : WithBot ℕ∞)) ≤ _
    apply iSup_le
    intro l
    obtain ⟨i,hi⟩ := hasKernel l.head
    let E := Ideal.primeSpectrumOrderIsoZeroLocusOfSurj (f i) (hs i) (I := RingHom.ker (f i)) rfl
    let u (j : Fin (l.length+1)) : PrimeSpectrum.zeroLocus (R := B) (RingHom.ker (f i)) :=
      ⟨l j,hi.trans (l.head_le j)⟩
    let L : LTSeries (PrimeSpectrum A) :=
      { length := l.length, toFun := fun j => E.symm (u j)
        step := fun j => E.symm.strictMono (show u j.castSucc < u j.succ from l.step j) }
    exact L.length_le_krullDim
  · exact ringKrullDim_le_of_surjective (f (Classical.choice ‹Nonempty I›)) (hs _)

variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] [CharZero k] [IsAlgClosed k]
    (D : Shape S) (F : Rules S)
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- At the marked point y of `finite_relative`, the coordinate algebra of the stabilizer
has the dimension of the common fixed scalars. -/
theorem marked_stabilizer_point_dimension_of_cover (y : D.Entry F → k)
    (cover : ∃ (I : Type) (_ : Finite I) (rep : I → D.FixedMarked F y)
      (q : I × {z : S → kˣ // D.Preserves z} → D.FixedMarked F y),
      (∀ p, (q p).val = F.scale p.2.val (rep p.1).val) ∧ Function.Surjective q ∧
      ∀ g, Finite {p // q p = g}) :
    ringKrullDim (D.markedCoordinates F y) = ringKrullDim (D.scalarCoordinatesOverField (k := k)) := by
  classical
  obtain ⟨I,hI,rep,q,he,hq,hf⟩ := cover
  let old (i : I) (z : D.ScalarWitness k) := q (i,z)
  let A := D.scalarGaugeImage F (k := k)
  let B := D.markedCoordinates F y
  have hmap (i : I) : B.map (D.pullMarked F (old i)) = A :=
    D.marked_translate_coordinates F y (rep i) (old i) (fun z => he (i,z))
  let r (i : I) : B →ₐ[k] A :=
    ((D.pullMarked F (old i)).comp B.val).codRestrict A fun b =>
      (hmap i).le ⟨b.val,b.property,rfl⟩
  have onto (i : I) : Function.Surjective (r i) := by
    intro c
    obtain ⟨b,hb,hbc⟩ := (hmap i).ge c.property
    exact ⟨⟨b,hb⟩,Subtype.ext hbc⟩
  have joint (b : B) (h : ∀ i, r i b = 0) : b = 0 := by
    apply Subtype.ext
    funext g
    obtain ⟨⟨i,z⟩,rfl⟩ := hq g
    exact congrFun (congrArg (fun a : A => a.val) (h i)) z
  have hIne : Nonempty I := by
    obtain ⟨⟨i,_⟩,_⟩ := hq ⟨identity F.n k,identity_ok F.n,transformed_id F.n D.src D.tgt y⟩
    exact ⟨i⟩
  exact (dim_finite_restrictions (fun i => (r i).toRingHom) onto joint).trans
    (D.scalar_image_dimension (k := k) F)

theorem marked_stabilizer_point_dimension (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (y : D.Entry F → k) (hy : OnClosure F.n D.src D.tgt x y) :
    ringKrullDim (D.markedCoordinates F y) = ringKrullDim (D.scalarCoordinatesOverField (k := k)) :=
  D.marked_stabilizer_point_dimension_of_cover F y (D.marked_finite_cover F T x ht hc y hy)

end LeanK6.Structure.Shape
