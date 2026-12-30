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

public import LeanK6.ColoredSpheres.Cabling.Conjugate

@[expose] public section

set_option autoImplicit false

/-! §4.2. Clutching. A disk with s marks is glued into the mark a of a disk
with t marks. On the groups of ordered motions the two factors act on
nested disks, hence commute, and the turn of the glued mark is the twist
of the small disk. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Sphere.Geo

variable {r : ℕ} {G : Type*} [Group G]

theorem commute_of_geo {t s : ℕ} (f : Twisted t r →* G) (g : Twisted s r →* G)
    (h : ∀ a b c d, a < b → b ≤ t → c < d → d ≤ s →
      Commute (f (geo r t a b)) (g (geo r s c d))) (x : Twisted t r) (y : Twisted s r) :
    Commute (f x) (g y) := by
  have one (c d) (hc : c < d) (hd : d ≤ s) (x : Twisted t r) : Commute (f x) (g (geo r s c d)) := by
    have le : (⊤ : Subgroup (Twisted t r)) ≤ (Subgroup.centralizer {g (geo r s c d)}).comap f := by
      rw [← geo_generate,Subgroup.closure_le]
      rintro _ ⟨a,b,ha,hb,rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr (h a b c d ha hb hc hd).eq
    exact Subgroup.mem_centralizer_singleton_iff.mp (le (Subgroup.mem_top x))
  have le : (⊤ : Subgroup (Twisted s r)) ≤ (Subgroup.centralizer {f x}).comap g := by
    rw [← geo_generate,Subgroup.closure_le]
    rintro _ ⟨c,d,hc,hd,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (one c d hc hd x).symm.eq
  exact Commute.symm (Subgroup.mem_centralizer_singleton_iff.mp (le (Subgroup.mem_top y)))

/-- The cuts of the large disk around the marks of the outer factor. -/
def outerCut (a s j : ℕ) : ℕ := if j ≤ a then j else j+(s-1)

def innerCut (a j : ℕ) : ℕ := a+j

variable {t s n a : ℕ}

theorem outer_cuts (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) : Cuts (outerCut a s) t n := by
  constructor
  · intro i j hij hj
    unfold outerCut
    split_ifs <;> omega
  · unfold outerCut
    split_ifs <;> omega

theorem inner_cuts (e : t+s = n+1) (ha : a < t) : Cuts (innerCut a) s n :=
  ⟨fun i j hij _ => by unfold innerCut; omega,by unfold innerCut; omega⟩

variable (r) in
def outerHom (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) : Twisted t r →* Twisted n r :=
  band r (outer_cuts e ha hs)

variable (r) in
def innerHom (e : t+s = n+1) (ha : a < t) : Twisted s r →* Twisted n r :=
  band r (inner_cuts e ha)

theorem outer_geo (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) {i j : ℕ} (hij : i < j) (hj : j ≤ t) :
    outerHom r e ha hs (geo r t i j) = geo r n (outerCut a s i) (outerCut a s j) :=
  band_geo _ hij hj

theorem inner_geo (e : t+s = n+1) (ha : a < t) {i j : ℕ} (hij : i < j) (hj : j ≤ s) :
    innerHom r e ha (geo r s i j) = geo r n (a+i) (a+j) :=
  band_geo _ hij hj

theorem clutch_commute (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) (x : Twisted t r) (y : Twisted s r) :
    Commute (outerHom r e ha hs x) (innerHom r e ha y) := by
  apply commute_of_geo
  intro i j c d hij hj hcd hd
  rw [outer_geo e ha hs hij hj,inner_geo e ha hcd hd]
  unfold outerCut
  by_cases h₁ : j ≤ a
  · rw [ite_eq_left h₁,ite_eq_left (by omega)]
    exact geo_commute (by omega) (by omega) (Or.inr (by omega))
  · rw [ite_eq_right h₁]
    by_cases h₂ : i ≤ a
    · rw [ite_eq_left h₂]
      exact geo_commute (by omega) (by omega) (Or.inl ⟨by omega,by omega⟩)
    · rw [ite_eq_right h₂]
      exact (geo_commute (by omega) (by omega) (Or.inr (by omega))).symm

variable (r) in
/-- The homomorphism of fundamental groups of the clutching map. -/
def clutchHom (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) :
    Twisted t r × Twisted s r →* Twisted n r :=
  (outerHom r e ha hs).noncommCoprod (innerHom r e ha) (clutch_commute e ha hs)

theorem clutchHom_mk (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) (x : Twisted t r) (y : Twisted s r) :
    clutchHom r e ha hs (x,y) = outerHom r e ha hs x * innerHom r e ha y := rfl

theorem clutch_inl (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) :
    (clutchHom r e ha hs).comp (MonoidHom.inl _ _) = outerHom r e ha hs := by
  apply MonoidHom.ext
  intro x
  change outerHom r e ha hs x * innerHom r e ha 1 = _
  rw [map_one,mul_one]

theorem clutch_inr (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) :
    (clutchHom r e ha hs).comp (MonoidHom.inr _ _) = innerHom r e ha := by
  apply MonoidHom.ext
  intro x
  change outerHom r e ha hs 1 * innerHom r e ha x = _
  rw [map_one,one_mul]

/-- The turn of the glued mark is the inverse of the turn of the outer
boundary of the glued disk: they are glued with opposite orientations. -/
theorem clutch_node (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) :
    outerHom r e ha hs (geo r t a (a+1)) = innerHom r e ha (geo r s 0 s) := by
  rw [outer_geo e ha hs (by omega) (by omega),inner_geo e ha (by omega) le_rfl]
  unfold outerCut
  rw [ite_eq_left le_rfl,ite_eq_right (by omega),show a+1+(s-1) = a+s by omega]
  rfl

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
