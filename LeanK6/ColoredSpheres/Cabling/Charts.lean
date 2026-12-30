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

public import LeanK6.ColoredSpheres.Cabling.Chord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 180000

/-! §4.5. The boundary components of the consecutive pairs of marks on the
universal cover of the sphere. Two of them with disjoint pairs meet in a
curve with two nodes. The canonical form has a primitive on the cover,
and its restriction to a component is the canonical form of the
restricted class. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Canonical Cochain Detection

section Descent
variable {A J X : Type} [Group A] [Group J] [MulAction A X] (π : A →* J)

/-- The points of a cover modulo the kernel of a map of groups. -/
def descentSetoid (X : Type) [MulAction A X] : Setoid X where
  r x y := ∃ g, π g = 1 ∧ g • x = y
  iseqv := by
    refine ⟨fun x => ⟨1,map_one _,one_smul _ _⟩,?_,?_⟩
    · rintro x _ ⟨g,hg,rfl⟩
      exact ⟨g⁻¹,by rw [map_inv,hg,inv_one],inv_smul_smul _ _⟩
    · rintro x _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩
      exact ⟨k*g,by rw [map_mul,hk,hg,one_mul],mul_smul _ _ _⟩

abbrev Descent (X : Type) [MulAction A X] : Type := Quotient (descentSetoid π X)

variable (onto : Function.Surjective π)

theorem section_eq (j : J) : π (Function.surjInv onto j) = j := Function.surjInv_eq onto j

@[instance_reducible] def descentAction (X : Type) [MulAction A X] : MulAction J (Descent π X) where
  smul j := Quotient.map (fun x => Function.surjInv onto j • x) (by
    rintro x _ ⟨g,hg,rfl⟩
    refine ⟨Function.surjInv onto j * g * (Function.surjInv onto j)⁻¹,?_,?_⟩
    · rw [map_mul,map_mul,hg,mul_one,← map_mul,mul_inv_cancel,map_one]
    · rw [mul_smul,mul_smul,inv_smul_smul])
  one_smul := by
    rintro ⟨x⟩
    refine Quotient.sound ⟨(Function.surjInv onto 1)⁻¹,?_,inv_smul_smul _ _⟩
    rw [map_inv,section_eq,inv_one]
  mul_smul := by
    rintro j k ⟨x⟩
    refine Quotient.sound ⟨Function.surjInv onto j * Function.surjInv onto k *
      (Function.surjInv onto (j*k))⁻¹,?_,?_⟩
    · rw [map_mul,map_mul,map_inv,section_eq,section_eq,section_eq,mul_inv_cancel]
    · rw [mul_smul,mul_smul,inv_smul_smul]

theorem descent_smul (g : A) (x : X) :
    (descentAction π onto X).smul (π g) (Quotient.mk (descentSetoid π X) x) =
      Quotient.mk (descentSetoid π X) (g • x) := by
  refine Quotient.sound ⟨g * (Function.surjInv onto (π g))⁻¹,?_,?_⟩
  · rw [map_mul,map_inv,section_eq,mul_inv_cancel]
  · rw [mul_smul,inv_smul_smul]

end Descent

section Meet
variable {h : Theory} {r : ℕ} (M : TwistedSpheres h r) {m : ℕ}

/-- Two nested disks. -/
theorem meet_nested {t s t' s' a a' : ℕ} (e : t+s = m+1) (e' : t'+s' = m+1) (ha : a < t)
    (ha' : a' < t') (h₁ : a ≤ a') (h₂ : a'+s' ≤ a+s) (lt : s'+1 ≤ s) (ht : 2 ≤ t) (hs' : 2 ≤ s') :
    ∃ (x : M.X t) (y : M.X s) (x' : M.X t') (y' : M.X s'), M.glue e ha x y = M.glue e' ha' x' y' := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨x⟩ := M.exists_point t ht
  obtain ⟨y⟩ := M.exists_point (s+1-s') (by omega)
  obtain ⟨z⟩ := M.exists_point s' hs'
  exact ⟨x,_,_,z,M.nested (t := t) (s := s+1-s') (u := s') (m := t') (l := s) (n := m) (a := a)
    (b := b) (by omega) e' (by omega) e ha (by omega) ha' (by omega) x y z⟩

/-- Two disjoint disks. -/
theorem meet_disjoint {t s t' s' a a' : ℕ} (e : t+s = m+1) (e' : t'+s' = m+1) (ha : a < t)
    (ha' : a' < t') (h₁ : a+s ≤ a') (hs : 2 ≤ s) (hs' : 2 ≤ s') (core : s+s' ≤ m) :
    ∃ (x : M.X t) (y : M.X s) (x' : M.X t') (y' : M.X s'), M.glue e ha x y = M.glue e' ha' x' y' := by
  obtain ⟨x⟩ := M.exists_point (m+2-s-s') (by omega)
  obtain ⟨y⟩ := M.exists_point s' hs'
  obtain ⟨z⟩ := M.exists_point s hs
  exact ⟨_,z,_,y,M.disjoint (t := m+2-s-s') (s := s') (u := s) (m := t) (l := t') (n := m) (a := a)
    (b := a'+1-s) (c := a') (by omega) e (by omega) e' (by omega) (by omega) ha ha' (by omega)
    (by omega) (by omega) (by omega) x y z⟩

end Meet

section Pairs
variable {n : ℕ}

/-- The members of the pairs, and of their complements, are consecutive. -/
def Consecutive (p : Pairs n) : Prop :=
  ∀ i, (∀ z ∈ p.selected.cut i, z.val = 0 → ∃ b, ∀ x : Fin n, x ∉ p.selected.cut i ↔
      b < x.val ∧ x.val ≤ b+(n-2)) ∧
    ((∀ z ∈ p.selected.cut i, z.val ≠ 0) → ∃ b, ∀ x : Fin n, x ∈ p.selected.cut i ↔
      b < x.val ∧ x.val ≤ b+2)

theorem pentagon_consecutive : Consecutive ⟨Fin 5,pentagon⟩ := by
  intro i
  constructor
  · intro z hz h0
    have key : ∀ i z : Fin 5, z ∈ pentagon.cut i → z.val = 0 →
        ∃ b : Fin 5, ∀ x : Fin 5, x ∉ pentagon.cut i ↔ b.val < x.val ∧ x.val ≤ b.val+(5-2) := by
      decide
    obtain ⟨b,hb⟩ := key i z hz h0
    exact ⟨b.val,hb⟩
  · intro h0
    have key : ∀ i : Fin 5, (∀ z ∈ pentagon.cut i, z.val ≠ 0) →
        ∃ b : Fin 5, ∀ x : Fin 5, x ∈ pentagon.cut i ↔ b.val < x.val ∧ x.val ≤ b.val+2 := by
      decide
    obtain ⟨b,hb⟩ := key i h0
    exact ⟨b.val,hb⟩

theorem mem_large (hn : 6 ≤ n) (i : Fin 3) (x : Fin n) :
    x ∈ (large n hn).cut i ↔ x.val = 2*i.val ∨ x.val = 2*i.val+1 := by
  change x ∈ (threePairs.cut i).map (Fin.castLEEmb hn) ↔ _
  rw [Finset.mem_map]
  have key : ∀ (i : Fin 3) (y : Fin 6), y ∈ threePairs.cut i ↔
      y.val = 2*i.val ∨ y.val = 2*i.val+1 := by decide
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (key i y).mp hy
  · intro hx
    have := i.isLt
    exact ⟨⟨x.val,by omega⟩,(key i _).mpr hx,rfl⟩

theorem large_consecutive (hn : 6 ≤ n) : Consecutive ⟨Fin 3,large n hn⟩ := by
  intro i
  constructor
  · intro z hz h0
    have hz' := (mem_large hn i z).mp hz
    refine ⟨1,fun x => ?_⟩
    have hx := mem_large hn i x
    have := x.isLt
    constructor
    · intro h
      have h' : ¬(x.val = 2*i.val ∨ x.val = 2*i.val+1) := fun q => h (hx.mpr q)
      omega
    · intro h q
      have := hx.mp q
      omega
  · intro h0
    have i0 : i.val ≠ 0 := by
      intro i0
      exact h0 ⟨0,by omega⟩ ((mem_large hn i _).mpr (by change 0 = _ ∨ 0 = _; omega)) rfl
    refine ⟨2*i.val-1,fun x => ?_⟩
    have hx := mem_large hn i x
    rw [hx]
    omega

theorem consecutive_consecutive (hn : 5 ≤ n) : Consecutive (consecutive n hn) := by
  by_cases h : n = 5
  · subst h
    exact pentagon_consecutive
  · have q : consecutive n hn = ⟨Fin 3,large n (by omega)⟩ := by
      unfold consecutive
      exact dite_eq_right h
    rw [q]
    exact large_consecutive _

end Pairs

end LeanK6.PeriodMaps.Harmonic
end
