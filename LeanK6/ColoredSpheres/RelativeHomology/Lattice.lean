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

public import LeanK6.Rigidity.PeriodMaps.Constituent

@[expose] public section

/-! Arithmetic step of §4.6. Finite sums of additive lattices allow
a noncanonical collection of stable forms on simple subrepresentations,
one for each constituent, to be used without a common coefficient ring. -/

noncomputable section
namespace LeanK6.PeriodMaps.Constituent

variable {K V Γ : Type*} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
  {ρ : Γ →* Module.End K V}

theorem lattice_whole [FiniteDimensional K V]
    (semi : (ordinary ρ).SplitAction) (g : Γ)
    (latt : ∀ w : Simple ρ, StableLattice (w.act g)) :
    StableLattice (ρ g) := by
  classical
  choose S fg span inv using latt
  let R (w : Simple ρ) := (S w).map (w.W.subtype.restrictScalars ℤ)
  have h : IsCompactElement (⊤ : Submodule K V) :=
    (Submodule.fg_iff_compact _).mp (Module.Finite.fg_top)
  obtain ⟨s,hs⟩ := h.exists_finset_of_le_iSup (fun w : Simple ρ => w.W)
    (le_of_eq (spans semi).symm)
  let L := ⨆ w ∈ s, R w
  refine ⟨L,Submodule.fg_biSup s R (fun i _ => (fg i).map _),?_,?_⟩
  · apply eq_top_iff.mpr
    refine hs.trans (iSup_le fun w => iSup_le fun hw => ?_)
    have incl : w.W.subtype '' (S w : Set w.W) ⊆ (L : Set V) := by
      rintro _ ⟨v,hv,rfl⟩
      exact (le_iSup₂ (f := fun j (_ : j ∈ s) => R j) w hw) (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
    have top := Submodule.span_mono (R := K) incl
    rw [← Submodule.map_span,span,Submodule.map_top,Submodule.range_subtype] at top
    exact top
  · let f := (ρ g).restrictScalars ℤ
    have each (w : Simple ρ) : (R w).map f = R w := by
      apply Submodule.ext
      intro x
      constructor
      · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
        exact Submodule.mem_map.mpr ⟨w.act g t,(inv w).mapsTo ht,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨z,hz,rfl⟩ := (inv w).surjOn ht
        exact Submodule.mem_map.mpr ⟨z.val,Submodule.mem_map.mpr ⟨z,hz,rfl⟩,rfl⟩
    have hL : L.map f = L := by simp only [L,Submodule.map_iSup,each]
    have inj := ((Module.End.isUnit_iff _).mp ((Group.isUnit g).map ρ)).injective
    exact ⟨fun x hx => hL ▸ (Submodule.mem_map_of_mem (f := f) hx),
      fun _ _ _ _ he => inj he,
      fun y hy => (show y ∈ L.map f by rwa [hL])⟩

/-- Recover a stable lattice from a positive power without diagonalizability. -/
theorem lattice_power (g : Γ) (n : ℕ) (hn : 0 < n)
    (latt : StableLattice (ρ (g^n))) : StableLattice (ρ g) := by
  obtain ⟨S,fg,sp,bij⟩ := latt
  let f (i : ℕ) := (ρ (g^i)).restrictScalars ℤ
  let R (i : ℕ) := S.map (f i)
  let L := ⨆ i ∈ Finset.range n, R i
  have inc (i : ℕ) (hi : i < n) : R i ≤ L := le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) => R j) i (Finset.mem_range.mpr hi)
  have zero : R 0 = S := by
    simp only [R,f,pow_zero,map_one]
    exact Submodule.map_id S
  have top : R n = S := by
    ext x
    exact ⟨fun h => by obtain ⟨a,ha,rfl⟩ := h; exact bij.mapsTo ha,
      fun hx => bij.surjOn hx⟩
  have nxt (i : ℕ) : (R i).map ((ρ g).restrictScalars ℤ) = R (i+1) := by
    unfold R
    rw [← Submodule.map_comp]
    simp only [f,pow_succ',map_mul]
    rfl
  refine ⟨L,Submodule.fg_biSup _ R (fun _ _ => fg.map _),?_,?_⟩
  · exact eq_top_iff.mpr ((le_of_eq sp.symm).trans
      (Submodule.span_mono (show S ≤ L from zero ▸ inc 0 hn)))
  · let u := (ρ g).restrictScalars ℤ
    have hL : L.map u = L := by
      simp only [L,u,Submodule.map_iSup,nxt]
      apply le_antisymm
      · refine iSup₂_le fun i hi => ?_
        have il := Finset.mem_range.mp hi
        rcases Nat.lt_or_eq_of_le il with lt|eq
        · exact inc _ lt
        · change i + 1 = n at eq
          rw [eq,top,← zero]
          exact inc 0 hn
      · refine iSup₂_le fun i hi => ?_
        have il := Finset.mem_range.mp hi
        cases i with
        | zero =>
          rw [zero,← top]
          have he : R n = R (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
          exact he.le.trans (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) => R (j+1)) (n-1) (Finset.mem_range.mpr (by omega)))
        | succ i => exact le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) => R (j+1)) i (Finset.mem_range.mpr (by omega))
    have inj := ((Module.End.isUnit_iff _).mp ((Group.isUnit g).map ρ)).injective
    exact ⟨fun x hx => hL ▸ (Submodule.mem_map_of_mem (f := u) hx),
      fun _ _ _ _ he => inj he,
      fun y hy => (show y ∈ L.map u by rwa [hL])⟩

end LeanK6.PeriodMaps.Constituent
