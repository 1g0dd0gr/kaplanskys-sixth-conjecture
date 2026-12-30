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

public import LeanK6.Rigidity.PeriodMaps.PermutationImage
public import Mathlib.Data.Fintype.Vector

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6100

/-! Counting place-permutation orbits on pairs of words gives the dimension
of the commutant. Every invariant kernel is the array of coefficients of
a unique endomorphism commuting with the image. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Orbit
open Module LinearMap
open scoped Classical

variable (k : Type*) [Field k] (I : Type*) [Fintype I] (m : ℕ)
local notation "V" => Functions k I m
local notation "W" => Words I m
local notation "S" => (placeImage k I m)
local notation "Y" => Sym (I × I) m

def pairKernel (q : Y → k) : Module.End k V where
  toFun f x := ∑ y, q (orbitPair x y) * f y
  map_add' f g := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem kernel_commutes (q : Y → k) (g : S) (f : V) :
    pairKernel k I m q (g • f) = g • pairKernel k I m q f := by
  apply commutesWithImage
  intro σ f
  ext x
  change (∑ y, q (orbitPair x y) * f (y ∘ σ)) =
    ∑ y, q (orbitPair (x ∘ σ) y) * f y
  refine Fintype.sum_equiv (permute σ) _ _ fun y => ?_
  change _ = q (orbitPair (x ∘ σ) (y ∘ σ)) * f (y ∘ σ)
  rw [orbitPair_perm]

def toCommutant : (Y → k) →ₗ[k] (V →ₗ[S] V) where
  toFun q :=
    { toFun := pairKernel k I m q
      map_add' := map_add _
      map_smul' := kernel_commutes k I m q }
  map_add' q r := by
    ext f x
    change (∑ y, (q (orbitPair x y) + r (orbitPair x y)) * f y) = _ + _
    simp only [add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' r q := by
    ext f x
    change (∑ y, (r * q (orbitPair x y)) * f y) = r * (∑ y, q (orbitPair x y) * f y)
    simp only [Finset.mul_sum, mul_assoc]

theorem kernel_entry (q : Y → k) (x y : W) :
    toCommutant k I m q (Pi.single y 1) x = q (orbitPair x y) := by
  change (∑ v, q (orbitPair x v) * (Pi.single y 1 : V) v) = _
  simp [Pi.single_apply, mul_ite]

theorem entry_invariant (F : V →ₗ[S] V) (x y : W) (σ : Equiv.Perm (Fin m)) :
    F (Pi.single (y ∘ σ) 1) (x ∘ σ) = F (Pi.single y 1) x := by
  have hy : place k I m σ (Pi.single (y ∘ σ) 1) = Pi.single y 1 := by
    ext z
    change (Pi.single (y ∘ σ) 1 : V) (z ∘ σ) = _
    have h : z ∘ σ = y ∘ σ ↔ z = y := (permute σ).injective.eq_iff
    simp [Pi.single_apply, h]
  let g : S := ⟨place k I m σ, place_mem k I m σ⟩
  have h := F.map_smul g (Pi.single (y ∘ σ) 1)
  change F (place k I m σ _) = place k I m σ _ at h
  rw [hy] at h
  exact (congrFun h x).symm

theorem kernel_bijective : Function.Bijective (toCommutant k I m) := by
  constructor
  · intro q r h
    ext s
    obtain ⟨x, y, rfl⟩ := orbitPair_exists s
    rw [← kernel_entry k I m q, ← kernel_entry k I m r, h]
  intro F
  choose a b hab using (orbitPair_exists (I:=I) (m:=m))
  let q : Y → k := fun s => F (Pi.single (b s) 1) (a s)
  have qeq (x y : W) : q (orbitPair x y) = F (Pi.single y 1) x := by
    let s := orbitPair x y
    obtain ⟨σ, hx, hy⟩ := orbitPair_exact (hab s)
    have eq := entry_invariant k I m F (a s) (b s) σ
    rw [hx, hy] at eq
    exact eq.symm
  refine ⟨q, ?_⟩
  have singleEq (y : W) : toCommutant k I m q (Pi.single y 1) = F (Pi.single y 1) := by
    ext x
    rw [kernel_entry, qeq]
  apply LinearMap.ext
  intro f
  have expand : (∑ y, f y • (Pi.single y 1 : V)) = f := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  change ((toCommutant k I m q).restrictScalars k) f = (F.restrictScalars k) f
  rw [← expand, map_sum, map_sum]
  exact Finset.sum_congr rfl fun y _ => by
    rw [map_smul, map_smul]
    exact congrArg (fun z => f y • z) (singleEq y)

theorem rank_commutant :
    finrank k (V →ₗ[S] V) = (Fintype.card I ^ 2 + m - 1).choose m := by
  rw [← (LinearEquiv.ofBijective _ (kernel_bijective k I m)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose,
    Fintype.card_prod, pow_two]

theorem image_bound [CharZero k] :
    (Fintype.card I ^ m) ^ 2 ≤ finrank k S * (Fintype.card I ^ 2 + m - 1).choose m := by
  haveI : IsSemisimpleRing S := place_semisimple k I m
  have h := commutant_bound k (E:=V) («S»:=S)
  rw [rank_commutant k I m] at h
  simpa only [Functions, Words, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fun, Fintype.card_fin] using h

theorem count_tuples :
    (Fintype.card I ^ 2 + m - 1).choose m ≤ (m + 1) ^ (Fintype.card I ^ 2) := by
  let count : Y → I × I → Fin (m + 1) := fun s a =>
    ⟨s.val.count a, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans s.property.le)⟩
  have inj : Function.Injective count := fun s t h => Subtype.ext <|
    Multiset.ext' fun a => congrArg Fin.val (congrFun h a)
  have h := Fintype.card_le_of_injective count inj
  simpa only [Sym.card_sym_eq_choose, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_two] using h

end LeanK6.ColoredSpheres.Orbit
end
