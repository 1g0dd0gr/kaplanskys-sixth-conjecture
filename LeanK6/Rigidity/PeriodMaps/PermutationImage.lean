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

public import LeanK6.Rigidity.PeriodMaps.SemisimpleDimension
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Sym.Card

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 6100

/-! The image of the algebra of place permutations and its commutant. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Orbit
open Module LinearMap
open scoped Classical

variable {I : Type*} {m : ℕ}

abbrev Words (I : Type*) (m : ℕ) := Fin m → I

def permute (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Words I m) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

def orbitPair (x y : Words I m) : Sym (I × I) m :=
  ⟨(List.ofFn fun a => (x a, y a) : List (I × I)), by simp⟩

theorem orbitPair_perm (x y : Words I m) (σ : Equiv.Perm (Fin m)) :
    orbitPair (x ∘ σ) (y ∘ σ) = orbitPair x y := by
  exact Subtype.ext (Quotient.sound (σ.ofFn_comp_perm fun a => (x a, y a)))

theorem orbitPair_exists (s : Sym (I × I) m) : ∃ x y, orbitPair x y = s := by
  rcases s with ⟨s, hs⟩
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  change l.length = m at hs
  subst m
  refine ⟨(fun i => (l.get i).1), (fun i => (l.get i).2), ?_⟩
  apply Subtype.ext
  change (↑(List.ofFn l.get) : Multiset (I × I)) = ↑l
  rw [List.ofFn_get]

theorem orbitPair_exact {x y u v : Words I m} (h : orbitPair x y = orbitPair u v) :
    ∃ σ : Equiv.Perm (Fin m), x ∘ σ = u ∧ y ∘ σ = v := by
  let f := fun i => (x i, y i)
  let g := fun i => (u i, v i)
  have eq (a : I × I) :
      Fintype.card {i // g i = a} = Fintype.card {i // f i = a} := by
    have hp : (List.ofFn g).Perm (List.ofFn f) :=
      Multiset.coe_eq_coe.mp (congrArg Subtype.val h.symm)
    have hc := hp.count_eq (a := a)
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [List.count_ofFn] using hc
  let e (a : I × I) := Fintype.equivOfCardEq (eq a)
  refine ⟨Equiv.ofFiberEquiv e, ?_, ?_⟩
  · exact funext fun i => congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)
  · exact funext fun i => congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)

variable (k : Type*) [Field k] (I : Type*) (m : ℕ)

abbrev Functions (k I : Type*) (m : ℕ) := Words I m → k

def place : Equiv.Perm (Fin m) →* Module.End k (Functions k I m) where
  toFun σ :=
    { toFun := fun f x => f (x ∘ σ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

def placeImage : Subalgebra k (Module.End k (Functions k I m)) :=
  (MonoidAlgebra.lift k _ _ (place k I m)).range

theorem place_mem (σ : Equiv.Perm (Fin m)) : place k I m σ ∈ placeImage k I m :=
  ⟨MonoidAlgebra.of k _ σ, MonoidAlgebra.lift_of (place k I m) σ⟩

theorem place_span (D : Submodule k (Module.End k (Functions k I m)))
    (h : ∀ σ, place k I m σ ∈ D) : (placeImage k I m).toSubmodule ≤ D := by
  rintro _ ⟨x, rfl⟩
  change MonoidAlgebra.lift k _ _ (place k I m) x ∈ D
  rw [MonoidAlgebra.lift_apply, Finsupp.sum]
  exact D.sum_mem fun σ _ => D.smul_mem _ (h σ)

theorem place_semisimple [CharZero k] : IsSemisimpleRing (placeImage k I m) := by
  haveI : NeZero (Nat.card (Equiv.Perm (Fin m)) : k) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
  let ρ := MonoidAlgebra.lift k _ _ (place k I m)
  exact ρ.rangeRestrict.toRingHom.isSemisimpleRing_of_surjective ρ.rangeRestrict_surjective

theorem commutesWithImage (F : Module.End k (Functions k I m))
    (h : ∀ σ, ∀ x, F (place k I m σ x) = place k I m σ (F x)) :
    ∀ g : placeImage k I m, ∀ x, F (g • x) = g • F x := by
  let D : Submodule k (Module.End k (Functions k I m)) :=
    { carrier := {g | ∀ x, F (g x) = g (F x)}
      zero_mem' := fun _ => map_zero F
      add_mem' := by
        intro a b ha hb x
        change F (a x + b x) = a (F x) + b (F x)
        rw [map_add, ha, hb]
      smul_mem' := by
        intro r a ha x
        change F (r • a x) = r • a (F x)
        rw [map_smul, ha] }
  intro g
  exact place_span k I m D h g.property

end LeanK6.ColoredSpheres.Orbit
end
