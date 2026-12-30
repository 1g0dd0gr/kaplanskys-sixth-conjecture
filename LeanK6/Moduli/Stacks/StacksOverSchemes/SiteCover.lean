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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Site
public import LeanK6.Moduli.Stacks.EtaleCharts.FormalLift
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingDown


@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine
set_option synthInstance.maxSize 7000

namespace SiteCover

universe u

variable {A B : Type} [CommRing A] [CommRing B]

theorem lift_prime_of_flat (f : A →+* B) (h : f.Flat)
    (p : Ideal A) (hp : p.IsPrime) (Q : Ideal B) (hQ : Q.IsPrime)
    (hle : p ≤ Q.comap f) : ∃ q : Ideal B, q.IsPrime ∧ q.comap f = p := by
  let := f.toAlgebra
  have : Module.Flat A B := h
  have : Q.LiesOver (Q.comap f) := ⟨rfl⟩
  obtain ⟨q,_,hq,hqp⟩ := Ideal.exists_ideal_le_liesOver_of_le Q hle
  exact ⟨q,hq,(q.over_def p).symm⟩

theorem lift_maximal (f : A →+* B) (m : Ideal A) (hm : m.IsMaximal)
    (q : Ideal B) (hq : q.IsPrime) (e : q.comap f = m) :
    ∃ n : Ideal B, n.IsMaximal ∧ n.comap f = m := by
  obtain ⟨n,hn,hle⟩ := Ideal.exists_le_maximal q hq.ne_top
  exact ⟨n,hn,(hm.eq_of_le (Ideal.comap_isPrime n f).ne_top
    (e ▸ Ideal.comap_mono (f := f) hle)).symm⟩

variable [Algebra ℂ A]

theorem character_of_maximal [Algebra.FiniteType ℂ A] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ φ : A →ₐ[ℂ] ℂ, RingHom.ker φ.toRingHom = m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  let e : ℂ ≃ₐ[ℂ] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m),?_⟩
  ext a
  change e.symm (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
  rw [map_eq_zero_iff e.symm e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

theorem character_ext (φ ψ : A →ₐ[ℂ] ℂ)
    (h : RingHom.ker φ.toRingHom = RingHom.ker ψ.toRingHom) : φ = ψ := by
  apply AlgHom.ext
  intro a
  have hmem : a - algebraMap ℂ A (φ a) ∈ RingHom.ker φ.toRingHom := by
    change φ (a - algebraMap ℂ A (φ a)) = 0
    rw [map_sub,φ.commutes]
    exact sub_self _
  rw [h] at hmem
  change ψ (a - algebraMap ℂ A (φ a)) = 0 at hmem
  rw [map_sub,ψ.commutes,sub_eq_zero] at hmem
  exact hmem.symm

variable {X Y : Affine}

def pointIdeal (x : X.C) : Ideal X.Coord := RingHom.ker (evaluate x).toRingHom

theorem pointIdeal_maximal (x : X.C) : (pointIdeal x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evaluate x).toRingHom
    (fun z => ⟨algebraMap ℂ X.Coord z,(evaluate x).commutes z⟩)

theorem pointIdeal_injective : Function.Injective (pointIdeal (X := X)) :=
  fun _ _ h => evaluate_injective (character_ext _ _ h)

theorem pointIdeal_surjective (m : Ideal X.Coord) (hm : m.IsMaximal) :
    ∃ x : X.C, pointIdeal x = m := by
  obtain ⟨φ,hφ⟩ := character_of_maximal m hm
  refine ⟨push φ X.universal,?_⟩
  rw [pointIdeal,evaluate_push_universal,hφ]

theorem pointIdeal_map (f : Regular X Y) (x : X.C) :
    pointIdeal (f.map x) = (pointIdeal x).comap f.pullCoord.toRingHom := by
  change RingHom.ker (evaluate (f.app x)).toRingHom =
    (RingHom.ker (evaluate x).toRingHom).comap f.pullCoord.toRingHom
  rw [← f.evaluate_pullCoord,RingHom.comap_ker]
  rfl

variable {ι : Type u} {S : Affine} {W : ι → Affine} (p : ∀ i, Regular (W i) S)

def OnPoints : Prop :=
  ∀ x : S.C, ∃ i, ∃ w : (W i).C, (p i).map w = x

def OnPrimes : Prop :=
  ∀ m : Ideal S.Coord, m.IsPrime →
    ∃ i, ∃ q : Ideal (W i).Coord, q.IsPrime ∧ q.comap (p i).pullCoord.toRingHom = m

theorem points_of_primes (h : OnPrimes p) : OnPoints p := by
  intro x
  have hm := pointIdeal_maximal x
  obtain ⟨i,q,hq,he⟩ := h (pointIdeal x) hm.isPrime
  obtain ⟨n,hn,en⟩ := lift_maximal _ _ hm q hq he
  obtain ⟨w,rfl⟩ := pointIdeal_surjective (X := W i) n hn
  exact ⟨i,w,pointIdeal_injective ((pointIdeal_map (p i) w).trans en)⟩

theorem primes_of_points_of_flat (h : ∀ i, (p i).pullCoord.toRingHom.Flat)
    (hs : OnPoints p) : OnPrimes p := by
  intro m hm
  obtain ⟨n,hn,hle⟩ := Ideal.exists_le_maximal m hm.ne_top
  obtain ⟨x,rfl⟩ := pointIdeal_surjective (X := S) n hn
  obtain ⟨i,w,rfl⟩ := hs x
  rw [pointIdeal_map] at hle
  exact ⟨i,lift_prime_of_flat _ (h i) m hm _ (pointIdeal_maximal w).isPrime hle⟩

theorem points_iff_primes (h : ∀ i, (p i).pullCoord.toRingHom.Etale) :
    OnPoints p ↔ OnPrimes p :=
  ⟨primes_of_points_of_flat p (fun i => (RingHom.Etale.iff_flat_and_formallyUnramified.mp (h i)).1),
    points_of_primes p⟩

abbrev spec (Z : Affine) : Site := Opposite.op (CommAlgCat.of ℂ Z.Coord)

abbrev arrow (f : Regular X Y) : spec X ⟶ spec Y := (CommAlgCat.ofHom f.pullCoord).op

def sieve : Sieve (spec S) :=
  Sieve.ofArrows (fun i => spec (W i)) (fun i => arrow (p i))

theorem mem_sieve (i : ι) : sieve p (arrow (p i)) :=
  Sieve.ofArrows_mk (fun j => spec (W j)) (fun j => arrow (p j)) i

theorem mem_sieve_iff {T : Site} (f : T ⟶ spec S) :
    sieve p f ↔ ∃ i, ∃ a : T ⟶ spec (W i), f = a ≫ arrow (p i) :=
  Sieve.mem_ofArrows_iff (fun i => spec (W i)) (fun i => arrow (p i)) f

theorem primes_of_jointlyEtale (h : JointlyEtale (sieve p)) : OnPrimes p := by
  intro m hm
  obtain ⟨T,f,hf,_,q,hq,e⟩ := h m hm
  obtain ⟨i,a,rfl⟩ := (mem_sieve_iff p f).mp hf
  refine ⟨i,q.comap a.unop.hom.toRingHom,Ideal.comap_isPrime q _,?_⟩
  rw [Ideal.comap_comap]
  exact e

theorem jointlyEtale_of_primes (h : ∀ i, (p i).pullCoord.toRingHom.Etale)
    (hs : OnPrimes p) : JointlyEtale (sieve p) := by
  intro m hm
  obtain ⟨i,q,hq,e⟩ := hs m hm
  exact ⟨spec (W i),arrow (p i),mem_sieve p i,h i,q,hq,e⟩

theorem jointlyEtale_iff_points (h : ∀ i, (p i).pullCoord.toRingHom.Etale) :
    JointlyEtale (sieve p) ↔ OnPoints p := by
  rw [points_iff_primes p h]
  exact ⟨primes_of_jointlyEtale p,jointlyEtale_of_primes p h⟩

theorem covering (h : ∀ i, (p i).pullCoord.toRingHom.Etale) (hs : OnPoints p) :
    sieve p ∈ etaleTopology (spec S) :=
  covers_etale _ _ ((jointlyEtale_iff_points p h).mpr hs)

end SiteCover

end LeanK6.Divisibility.Algebraic.Fibered
end
