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

public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Integral

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Normalization
open scoped Classical

structure Components (ι R : Type) [Fintype ι] [CommRing R] where
  val : ι → R
  idem : ∀ i, val i * val i = val i
  orthogonal : ∀ i j, i ≠ j → val i * val j = 0
  total : ∑ i, val i = 1

namespace Components
variable {ι R S T : Type} [Fintype ι] [CommRing R] [CommRing S] [CommRing T]

@[ext] theorem ext {e e' : Components ι R} (h : ∀ i, e.val i = e'.val i) : e = e' := by
  cases e
  cases e'
  congr
  exact funext h

def map (e : Components ι R) (f : R →+* S) : Components ι S where
  val i := f (e.val i)
  idem i := by rw [← map_mul,e.idem]
  orthogonal i j h := by rw [← map_mul,e.orthogonal i j h,map_zero]
  total := by rw [← map_sum,e.total,map_one]

theorem map_val (e : Components ι R) (f : R →+* S) (i : ι) :
    (e.map f).val i = f (e.val i) := rfl

theorem map_id (e : Components ι R) : e.map (RingHom.id R) = e := rfl

theorem map_comp (e : Components ι R) (f : R →+* S) (g : S →+* T) :
    (e.map f).map g = e.map (g.comp f) := rfl

def oneAt (R : Type) [CommRing R] (i : ι) : Components ι R where
  val j := if j = i then 1 else 0
  idem j := by by_cases h : j = i <;> simp [h]
  orthogonal j k h := by
    by_cases h' : j = i
    · subst j
      simp [Ne.symm h]
    · simp [h']
  total := by simp

theorem oneAt_self (i : ι) : (oneAt R i).val i = 1 := ite_eq_left rfl

theorem oneAt_other {i j : ι} (h : i ≠ j) : (oneAt R i).val j = 0 := ite_eq_right (Ne.symm h)

theorem oneAt_unique [Nontrivial R] {i j : ι} (h : oneAt R i = oneAt R j) : i = j := by
  by_contra h'
  have a := congrArg (fun e => e.val j) h
  rw [oneAt_self,oneAt_other h'] at a
  exact zero_ne_one a

theorem map_oneAt (f : R →+* S) (i : ι) : (oneAt R i).map f = oneAt S i := by
  apply ext
  intro j
  by_cases h : i = j
  · subst j
    rw [map_val,oneAt_self,oneAt_self,map_one]
  · rw [map_val,oneAt_other h,oneAt_other h,map_zero]

theorem oneAt_iff (e : Components ι R) (i : ι) : e = oneAt R i ↔ e.val i = 1 := by
  refine ⟨fun h => h ▸ oneAt_self i,fun h => ext fun j => ?_⟩
  by_cases p : i = j
  · subst j
    rw [h,oneAt_self]
  rw [oneAt_other p,← one_mul (e.val j),← h,e.orthogonal i j p]

theorem oneAt_of_unit (e : Components ι R) {i : ι} (h : IsUnit (e.val i)) : e = oneAt R i :=
  (oneAt_iff e i).mpr (h.mul_left_cancel ((e.idem i).trans (mul_one _).symm))

theorem existsUnique_oneAt [IsDomain R] (e : Components ι R) :
    ∃! i : ι, e = oneAt R i := by
  obtain ⟨i,hi⟩ : ∃ i, e.val i ≠ 0 := by
    by_contra! h
    have p := e.total
    simp [h] at p
  have h := (oneAt_iff e i).mpr (mul_left_cancel₀ hi ((e.idem i).trans (mul_one _).symm))
  exact ⟨i,h,fun j hj => oneAt_unique (hj.symm.trans h)⟩

theorem oneAt_mul_iff (i : ι) (s : ι → R) :
    (∀ j, (oneAt R i).val j * s j = 0) ↔ s i = 0 := by
  refine ⟨fun h => by simpa only [oneAt_self,one_mul] using h i,fun h j => ?_⟩
  by_cases p : i = j
  · subst j
    rw [h,mul_zero]
  rw [oneAt_other p,zero_mul]

end Components

end LeanK6.Divisibility.RootAlgebra.Normalization
end
