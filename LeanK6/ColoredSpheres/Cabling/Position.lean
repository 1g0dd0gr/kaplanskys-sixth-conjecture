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

public import LeanK6.ColoredSpheres.Cabling.Faces
public import LeanK6.ColoredSpheres.Cabling.Pass
public import LeanK6.Rigidity.PeriodMaps.BoundaryCharts
public import LeanK6.Rigidity.Cohomology.Geometry.GeoEndpoints

@[expose] public section

set_option autoImplicit false

/-! §4.5. The boundary components of a sphere. The marks are divided into
two parts. The part with the distinguished marking contains the outside
of the disk, and the marks of the other part fill a disk. A braid moves a
round disk to it, and no braid is used when these marks are consecutive. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Canonical
open LeanK6.PeriodMaps.Sphere.Geo (positive positions_positive)
open Equiv

theorem interval_le {m b : ℕ} {F : Finset (Fin m)} (pos : 0 < F.card)
    (h : ∀ k : Fin m, k ∈ F ↔ b ≤ k.val ∧ k.val < b+F.card) : b+F.card ≤ m := by
  by_contra hn
  have e : F.map Fin.valEmbedding = Finset.Ico b m := by
    ext x
    rw [Finset.mem_map,Finset.mem_Ico]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨((h k).mp hk).1,k.isLt⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨x,h₂⟩,(h _).mpr ⟨h₁,by change x < _; omega⟩,rfl⟩
  have c := congrArg Finset.card e
  rw [Finset.card_map,Nat.card_Ico] at c
  omega

/-- A disk which contains the marks of F and no others: the round disk
behind the first `a` marks after a motion of the marks. -/
structure Position {m : ℕ} (F : Finset (Fin m)) where
  a : ℕ
  le : a+F.card ≤ m
  braid : Disk m
  marks : ∀ k : Fin m, k ∈ F ↔ ∃ x, a ≤ x ∧ x < a+F.card ∧ place m braid x = k.val
  straight : ∀ b, (∀ k : Fin m, k ∈ F ↔ b ≤ k.val ∧ k.val < b+F.card) → a = b ∧ braid = 1

def initial {m s : ℕ} (h : s ≤ m) : {x : Fin m // x.val < s} ≃ Fin s where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,by omega⟩,x.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_position {m : ℕ} (F : Finset (Fin m)) (pos : 0 < F.card) :
    Nonempty (Position F) := by
  have cm : F.card ≤ m := by
    have := F.card_le_univ
    rwa [Fintype.card_fin] at this
  by_cases hI : ∃ b, ∀ k : Fin m, k ∈ F ↔ b ≤ k.val ∧ k.val < b+F.card
  · obtain ⟨b,hb⟩ := hI
    have le := interval_le pos hb
    refine ⟨⟨b,le,1,fun k => ?_,fun c hc => ⟨?_,rfl⟩⟩⟩
    · rw [hb k,place_pure (Subgroup.one_mem _)]
      constructor
      · intro h
        exact ⟨k.val,h.1,h.2,rfl⟩
      · rintro ⟨x,h₁,h₂,e⟩
        change x = k.val at e
        rw [← e]
        exact ⟨h₁,h₂⟩
    · have lc := interval_le pos hc
      have h₁ := (hc ⟨b,by omega⟩).mp ((hb _).mpr ⟨le_rfl,by change b < _; omega⟩)
      have h₂ := (hb ⟨c,by omega⟩).mp ((hc _).mpr ⟨le_rfl,by change c < _; omega⟩)
      exact le_antisymm h₂.1 h₁.1
  · let f : {x : Fin m // x.val < F.card} ≃ {x : Fin m // x ∈ F} :=
      (initial cm).trans F.equivFin.symm
    let σ : Perm (Fin m) := f.extendSubtype
    have inside (x : Fin m) (h : x.val < F.card) : σ x ∈ F := f.extendSubtype_mem x h
    have outside (x : Fin m) (h : ¬x.val < F.card) : σ x ∉ F := f.extendSubtype_not_mem x h
    refine ⟨⟨0,by omega,positive σ,fun k => ⟨fun hk => ?_,?_⟩,fun c hc => absurd ⟨c,hc⟩ hI⟩⟩
    · refine ⟨(σ.symm k).val,Nat.zero_le _,?_,?_⟩
      · by_contra hn
        have := outside (σ.symm k) (by omega)
        rw [σ.apply_symm_apply] at this
        exact this hk
      · rw [place_positions,positions_positive,σ.apply_symm_apply]
    · rintro ⟨x,-,hx,e⟩
      have q : σ ⟨x,by omega⟩ = k := by
        have h := place_positions (positive σ) ⟨x,by omega⟩
        rw [positions_positive] at h
        exact Fin.ext (h.symm.trans e)
      rw [← q]
      exact inside _ (by change x < _; omega)

variable {m n : ℕ}

/-- The marks of the sphere in the part without the distinguished one.
The mark 0 is the outside of the disk and the mark `k+1` is the mark
`k` of the disk. -/
def strands (e : m+1 = n) (d : Partition n) : Finset (Fin m) :=
  Finset.univ.filter fun k => (⟨k.val+1,by omega⟩ : Fin n) ∉ d.val

theorem mem_strands (e : m+1 = n) (d : Partition n) (k : Fin m) :
    k ∈ strands e d ↔ (⟨k.val+1,by omega⟩ : Fin n) ∉ d.val := by
  rw [strands,Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem strands_card (e : m+1 = n) (d : Partition n) :
    d.val.card + (strands e d).card = n := by
  subst e
  have q : (strands rfl d).map (Fin.succEmb m) = d.valᶜ := by
    ext x
    rw [Finset.mem_map,Finset.mem_compl]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact (mem_strands rfl d k).mp hk
    · intro hx
      rcases Fin.eq_zero_or_eq_succ x with rfl|⟨k,rfl⟩
      · exact absurd (d.property.2.2 0 rfl) hx
      · exact ⟨k,(mem_strands rfl d k).mpr hx,rfl⟩
  have c := congrArg Finset.card q
  rw [Finset.card_map,Finset.card_compl,Fintype.card_fin] at c
  have le := d.val.card_le_univ
  rw [Fintype.card_fin] at le
  omega

theorem strands_two (e : m+1 = n) (d : Partition n) : 2 ≤ (strands e d).card := by
  have h₁ := strands_card e d
  have h₂ := d.property.2.1
  omega

theorem strands_lt (e : m+1 = n) (d : Partition n) : (strands e d).card+1 ≤ m := by
  have h₁ := strands_card e d
  have h₂ := d.property.1
  omega

/-- The disk of a boundary component. -/
def position (e : m+1 = n) (d : Partition n) : Position (strands e d) :=
  (exists_position _ (by have := strands_two e d; omega)).some

section Root
variable (r : ℕ) {A : Type*} [Group A]

/-- An element of order dividing r as a homomorphism on the root group. -/
def rootHom (x : A) (hx : x ^ r = 1) : Four.Root r →* A :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift r
    ⟨zmultiplesHom (Additive A) (Additive.ofMul x),by
      change ((r : ℤ) • Additive.ofMul x) = 0
      rw [natCast_zsmul,← ofMul_pow,hx,ofMul_one]⟩)

theorem rootHom_power (x : A) (hx : x ^ r = 1) (a : ℤ) :
    rootHom r x hx (Multiplicative.ofAdd (a : ZMod r)) = x ^ a := by
  change Additive.toMul (ZMod.lift r _ (a : ZMod r)) = x ^ a
  rw [ZMod.lift_coe]
  rfl

theorem rootHom_one (x : A) (hx : x ^ r = 1) :
    rootHom r x hx (Multiplicative.ofAdd 1) = x := by
  have h := rootHom_power r x hx 1
  rwa [Int.cast_one,zpow_one] at h

variable {r}

theorem root_exists (t : Four.Root r) :
    ∃ a : ℤ, t = (Multiplicative.ofAdd (1 : ZMod r)) ^ a := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective t.toAdd
  refine ⟨a,?_⟩
  rw [← ofAdd_zsmul,zsmul_one,ha]
  rfl

theorem root_ext {f g : Four.Root r →* A}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  apply MonoidHom.ext
  intro t
  obtain ⟨a,rfl⟩ := root_exists t
  rw [map_zpow,map_zpow,h]

theorem rootHom_center (x : A) (hx : x ^ r = 1) (hc : x ∈ Subgroup.center A) (t : Four.Root r) :
    rootHom r x hx t ∈ Subgroup.center A := by
  obtain ⟨a,rfl⟩ := root_exists t
  rw [map_zpow,rootHom_one]
  exact Subgroup.zpow_mem _ hc a

end Root

variable {r : ℕ}

theorem geo_center_full (m : ℕ) : geo r m 0 m ∈ Subgroup.center (Twisted m r) := by
  have le : (⊤ : Subgroup (Twisted m r)) ≤ Subgroup.centralizer {geo r m 0 m} := by
    rw [← geo_generate,Subgroup.closure_le]
    rintro _ ⟨a,b,-,hb,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (geo_commute (Nat.zero_le _) le_rfl (Or.inl ⟨Nat.zero_le _,hb⟩)).symm.eq
  exact Subgroup.mem_center_iff.mpr fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (le (Subgroup.mem_top g))

theorem geo_single (m a : ℕ) :
    geo r m a (a+1) = QuotientGroup.mk' _ ((1,span m a (a+1)) : Motion m) := by
  refine congrArg (QuotientGroup.mk' _) (Prod.ext (Subtype.ext ?_) rfl)
  change twist m a (a+1-a) = 1
  rw [Nat.add_sub_cancel_left]
  simp only [twist,under,over,mul_one]

theorem geo_center_single (m a : ℕ) : geo r m a (a+1) ∈ Subgroup.center (Twisted m r) := by
  rw [geo_single]
  exact Subgroup.mem_center_iff.mpr fun g => (wind_commute _ g).symm.eq

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
